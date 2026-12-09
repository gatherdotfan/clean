import RunReplay

/-! A ledger of blocks with many transactions, for timing `leansol replay` end to end offline.

    ledger STATE OUT [BLOCKS [TRANSACTIONS [VOTES [CHECKS [HOT [BUSY]]]]]]     (defaults 120 380 0 1 0 8)

STATE is a store a snapshot was loaded into (`leansol snapshot`), such as tests/snapshots/snapshot-444's;
it is only read. OUT is a new directory: the blocks go there as `leansol replay --blocks` reads them, one
for each slot after the snapshot's, each built on the one before.

Each block is made as a leader makes one (`RunReplay.lead`), so its footer states the bank hash the
leader's execution gave. Replaying them (`leansol replay --state STATE --blocks OUT --count BLOCKS
--signatures 0 --workers N`) must give that bank hash for every block. The transactions:

- the first block: transfers from the richest of the validators' identities to 256 payers of our own;
- every block after: TRANSACTIONS transactions, each a signature checked by the ed25519 precompile (so
  that it takes a worker about as long as an average mainnet transaction) and two transfers from one of
  the payers (chosen at random) to two recipients, each one of 8 busy ones (one time in seven) or one of
  3,000 others, so that transactions wait for each other as on mainnet, through their payers and the busy
  recipients; and 20 accounts more, read only (of 400, which hold nothing), so that each names about as
  many as mainnet's do.

With CHECKS, each transaction checks that many signatures (one precompile instruction each), not one; with HOT
(not 0), one that pays a busy recipient checks HOT; and with BUSY, there are that many busy recipients, not 8. So
the workers' time per transaction, and how long the chains of transactions that wait one on another take, can be
made about mainnet's, where the transactions on hot accounts take the longest (a transaction larger than a packet
is not refused here).

With VOTES (not 0), in every VOTES-th block the last transaction also pays 1,000 lamports into a vote account the
footer credits, and in the block after it the first transaction does: so that the footer's accounts change while
the block runs, late and early.

The signatures are not real (`leansol replay` without `--signatures` does not check them). Each footer
holds certificates naming every validator: for the slot eight back (rewarded) and the parent (final),
so the footer credits the vote accounts as on mainnet. Their signatures are not real either. -/

open RunReplay

/-- A key of our own, by name. -/
def keyOf (name : String) : ByteArray := Sha256.hash name.toUTF8

/-- `n` keys of our own, by name. -/
def keysOf (name : String) (n : Nat) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := Array.emptyWithCapacity n
  for i in [0:n] do
    out := out.push (keyOf s!"{name} {i}")
  return out

/-- A system transfer of `lamports` from `source` to `dest`. -/
def transfer (source dest : ByteArray) (lamports : UInt64) : Tx.Instruction :=
  ⟨Sbpf.systemProgram, #[⟨source, true, true⟩, ⟨dest, false, true⟩], Wire.putU64 (u64 2 |>.extract 0 4) lamports⟩

/-- `ix` naming `extra` too, read-only (the system program reads only its first two accounts). -/
def naming (ix : Tx.Instruction) (extra : Array ByteArray) : Tx.Instruction := Id.run do
  let mut accounts := ix.accounts
  for key in extra do
    accounts := accounts.push ⟨key, false, false⟩
  return { ix with accounts := accounts }

/-- A check of one signature by the ed25519 precompile (what makes these transactions take a worker about as
long as mainnet's): `key`'s `signature` of `message` (32 bytes), all in the instruction's own data. -/
def verify (key signature message : ByteArray) : Tx.Instruction := Id.run do
  let mut d := (ByteArray.empty.push 1).push 0
  for x in #[48, 0xFFFF, 16, 0xFFFF, 112, 32, 0xFFFF] do
    d := (d.push (x % 256).toUInt8).push (x / 256).toUInt8
  return ⟨Bank.ed25519Program, Array.emptyWithCapacity 0, ((d ++ key) ++ signature) ++ message⟩

/-- A transaction of `instructions` paid by `payer`, under `blockhash`, its signatures not real. -/
def txOf (payer : ByteArray) (instructions : Array Tx.Instruction) (blockhash : ByteArray) : Tx.Transaction := Id.run do
  let m := Tx.compile payer instructions blockhash
  let signed := m.serialize
  let mut sigs : Array ByteArray := Array.emptyWithCapacity m.signers
  for i in [0:m.signers] do
    sigs := sigs.push (Sha256.hash (signed.push i.toUInt8) ++ Sha256.hash signed)
  ⟨sigs, m, signed, ""⟩

/-- A bitmap naming the first `n` validators. -/
def everyone (n : Nat) : ByteArray := Id.run do
  let mut b := ((ByteArray.empty.push 0).push (n % 256).toUInt8).push (n / 256).toUInt8
  for k in [0:(n + 7) / 8] do
    let bits := if 8 * k + 8 <= n then 255 else (1 <<< (n - 8 * k)) - 1
    b := b.push bits.toUInt8
  return b

/-- Certificates naming `n` validators: slot `final` (block `finalId`) final, and slot `rewarded` (block
`rewardedId`) voted for; or none if `rewarded` is 0. -/
def certsOf (n : Nat) (final : UInt64) (finalId : ByteArray) (rewarded : UInt64) (rewardedId : ByteArray) : ByteArray := Id.run do
  if rewarded == 0 then
    return ((ByteArray.empty.push 0).push 0).push 0
  let bits := everyone n
  let sig := Sbpf.zeros ByteArray.empty 96
  let mut c := (ByteArray.empty.push 1) ++ u64 final ++ finalId ++ sig
  c := c.push (bits.size % 256).toUInt8 |>.push (bits.size / 256).toUInt8
  c := (c ++ bits).push 0
  -- (no one voted to skip it; everyone voted for its block)
  c := c.push 0
  c := (((c.push 1) ++ u64 rewarded) ++ rewardedId) ++ sig
  c := Wire.putVarint c bits.size.toUInt64 ++ bits
  return c

/-! ### Validators as many as mainnet's

    ledger voters STATE COUNT

adds COUNT validators to the store STATE (a copy: it is changed in place), so that a footer credits about as
many vote accounts as a mainnet block's does: each a vote account of 3,762 bytes in the present layout as
mainnet holds them (a BLS key, 31 votes, one authorised voter, 64 entries of credits; its fees collected by
the vote account itself), filed into the store's shards, and a stake in each epoch the manifest records
(`manifest.bin` is rewritten with them). Nobody holds stake accounts for them: they hold their stake until
the first epoch the store's manifest does not record. The store's lattice hash and capitalization stay as
they were (replays start from them, and only their change is checked). -/

/-- A vote account's data (3,762 bytes): identity `node`, fees collected by the account `vote` itself, a BLS
key of its own, 31 votes up to `slot`, its root 40 slots back, one authorised voter, 64 entries of credits up to
`epoch` or more, a timestamp. -/
def voteData (vote node : ByteArray) (seed : Nat) (slot epoch : UInt64) : ByteArray := Id.run do
  let mut b := Wire.putU32 (ByteArray.emptyWithCapacity 3762) 3
  -- identity, withdrawer, the inflation rewards' collector, the block fees' collector
  b := ((b ++ node) ++ node) ++ vote ++ vote
  -- commissions (inflation, block fees), and what is pending
  b := Wire.putU64 (Wire.putU16 (Wire.putU16 b 500) 10000) 0
  -- (a BLS key of its own: a validator whose key another also uses is not ranked, and never credited)
  b := (b.push 1 ++ Sha256.hash vote) ++ (Sha256.hash node).extract 0 16
  b := Wire.putU64 b 31
  for k in [0:31] do
    b := Wire.putU32 (Wire.putU64 (b.push 0) (slot - 30 + k.toUInt64)) (31 - k).toUInt64
  b := Wire.putU64 (b.push 1) (slot - 40)
  b := Wire.putU64 (Wire.putU64 b 1) epoch ++ node
  let last := if epoch >= 63 then epoch else 63
  b := Wire.putU64 b 64
  let mut total : UInt64 := 0
  for k in [0:64] do
    let before := total
    total := total + 400000 + ((k * 7919 + seed * 104729) % 30000).toUInt64
    b := Wire.putU64 (Wire.putU64 (Wire.putU64 b (last - 63 + k.toUInt64)) total) before
  b := Wire.putU64 (Wire.putU64 b slot) 1764800000
  while b.size < 3762 do
    b := b.push 0
  return b

/-- Where the manifest's epoch stakes begin (their count), found as `Snapshot.parse` finds it; `Wire.bad` if
not. -/
def stakesStart (b : ByteArray) : Nat := Id.run do
  if b.size < 64 then
    return Wire.bad
  let mut o := 8
  o := if Wire.u8 b o == 1 then o + 33 else o + 1
  o := Wire.adv b (Wire.skipVec b o 56) 8
  o := Wire.skipVec b o 16
  if !(Wire.ok o) || o + 72 > b.size then
    return Wire.bad
  o := Wire.skipVec b (o + 72) 16
  if !(Wire.ok o) || o + 41 > b.size then
    return Wire.bad
  o := o + 40
  o := if Wire.u8 b o == 1 then o + 9 else o + 1
  if o + 330 > b.size then
    return Wire.bad
  o := o + 104 + 16 + 33 + 8 + 66 + 33 + 48
  let (afterVotes, _, _) := Snapshot.voteAccounts b o false
  if !(Wire.ok afterVotes) then
    return Wire.bad
  o := Snapshot.restOfStakes b afterVotes 96
  o := Wire.skipVec b (Wire.skipVec b (Wire.skipVec b o 32) 32) 40
  if !(Wire.ok o) || o + 17 > b.size then
    return Wire.bad
  o := o + 9
  let storages := (Wire.u64 b o).toNat
  o := o + 8
  if storages > b.size then
    return Wire.bad
  for _ in [0:storages] do
    o := Wire.skipVec b (Wire.adv b o 8) 16
  if !(Wire.ok o) || o + 120 > b.size then
    return Wire.bad
  o := Wire.skipVec b (Wire.skipVec b (o + 120) 8) 40
  if !(Wire.ok o) || o + 8 > b.size then
    return Wire.bad
  o := o + 8
  if o < b.size then
    o := if Wire.u8 b o == 1 then Wire.adv b o 89 else o + 1
  if o < b.size then
    o := if Wire.u8 b o == 1 then Wire.adv b o 33 else o + 1
  return o

/-- The manifest `b` with the vote accounts `entries` (`count` of them, as an epoch's stakes record them,
with `added` stake in all) in each epoch's stakes, and that epoch's total stake grown by `added`. -/
def withVoters (b entries : ByteArray) (count : Nat) (added : UInt64) : Option ByteArray := Id.run do
  let start := stakesStart b
  if !(Wire.ok start) || start + 8 > b.size then
    return none
  let epochs := (Wire.u64 b start).toNat
  let mut out := b.extract 0 (start + 8)
  let mut o := start + 8
  for _ in [0:epochs] do
    if o + 20 > b.size || Wire.u32 b (o + 8) != 0 then
      return none
    let n := Wire.u64 b (o + 12)
    let (afterVotes, _, _) := Snapshot.voteAccounts b (o + 12) false
    let totalAt := Snapshot.restOfStakes b afterVotes 104
    if !(Wire.ok totalAt) || totalAt + 16 > b.size then
      return none
    out := Wire.putU64 (out ++ b.extract o (o + 12)) (n + count.toUInt64)
    out := (out ++ b.extract (o + 20) afterVotes) ++ entries
    out := Wire.putU64 (out ++ b.extract afterVotes totalAt) (Wire.u64 b totalAt + added)
    -- (then the nodes' vote accounts and the authorised voters, as they were)
    let nodes := (Wire.u64 b (totalAt + 8)).toNat
    let mut e := totalAt + 16
    for _ in [0:nodes] do
      e := Wire.adv b (Wire.skipVec b (Wire.adv b e 32) 32) 8
    e := Wire.skipVec b e 64
    if !(Wire.ok e) then
      return none
    out := out ++ b.extract (totalAt + 8) e
    o := e
  return some (out ++ b.extract o b.size)

/-- `ledger voters STATE COUNT`. -/
def addVoters (stateDir : String) (count : Nat) : IO Unit := do
  let state ← Sys.readFile s!"{stateDir}/state.json" 65536
  let shardCount := (RunBlock.number (RunBlock.jsonField state "shards" 0)).toNat
  let seed := Wire.u64 (Hex.decode (RunBlock.jsonField state "seed" 0)) 0
  let mfd ← Sys.openFile s!"{stateDir}/manifest.bin" 0
  let old ← Sys.readAt mfd 0 (← Sys.fileSize mfd).toNat
  Sys.close mfd
  let manifest := Snapshot.parse old
  if manifest.error != "" || shardCount == 0 then
    IO.println s!"{stateDir}: {manifest.error}"
    return
  let slot := manifest.slot
  let epoch := manifest.epoch
  -- (what keeps 3,762 bytes from rent)
  let rentExempt : UInt64 := 27074400
  -- the vote accounts, and as an epoch's stakes record them
  let mut entries := ByteArray.emptyWithCapacity (count * 3900)
  let mut added : UInt64 := 0
  let mut accounts : Array (ByteArray × ByteArray) := Array.emptyWithCapacity count
  for k in [0:count] do
    let vote := keyOf s!"vote {k}"
    let node := keyOf s!"node {k}"
    let data := voteData vote node k slot epoch
    let stake : UInt64 := 1000000000000 * (1 + (k % 50).toUInt64)
    added := added + stake
    entries := Wire.putU64 (Wire.putU64 (Wire.putU64 (entries ++ vote) stake) rentExempt) data.size.toUInt64 ++ data
    entries := Wire.putU64 ((entries ++ Bank.voteProgram).push 0) 0xFFFFFFFFFFFFFFFF
    accounts := accounts.push (vote, data)
  -- filed into the shards
  for id in [0:shardCount] do
    let mut shard ← Accounts.Shard.openUpdate stateDir id seed
    let mut pending := ByteArray.emptyWithCapacity 4300000
    let mut filed := 0
    for p in accounts do
      let vote := p.1
      let data := p.2
      if Accounts.shardOf vote 0 shardCount == id then
        let buf := (vote ++ Bank.voteProgram) ++ data
        let (entry, loc) ← shard.locate pending buf 0
        if entry == 0 || loc != Accounts.none_ then
          IO.println s!"{stateDir}: shard {id} cannot take vote account {Base58.encode vote}"
          return
        let r := Accounts.record buf 0 32 rentExempt Accounts.noRent slot false 64 data.size
        shard ← shard.point entry true (Accounts.Shard.keyOf r 0) (shard.flushed + pending.size.toUInt64)
        pending := pending ++ r
        filed := filed + 1
    let fresh := s!"{stateDir}/index-{if id < 10 then "0" else ""}{id}.new"
    shard ← shard.closeTo pending fresh
    let moved ← if shard.failed then pure false else Sys.rename fresh (Accounts.Shard.path stateDir "index" id)
    if !moved then
      IO.println s!"{stateDir}: shard {id} could not be written"
      return
    IO.println s!"shard {id}: {filed} vote accounts filed"
  match withVoters old entries count added with
  | none => IO.println s!"{stateDir}/manifest.bin: its epoch stakes could not be found"
  | some b =>
    let check := Snapshot.parse b
    if check.error != "" then
      IO.println s!"the new manifest does not parse: {check.error}"
      return
    if !(← Sys.writeFileMode s!"{stateDir}/manifest.bin" b 0x1a4) then
      IO.println s!"cannot write {stateDir}/manifest.bin"
      return
    for e in check.epochStakes do
      IO.println s!"epoch {e.epoch}: {e.voters.size} validators, {e.total} staked"
    IO.println s!"slot {slot}, epoch {epoch}, {manifest.slotsPerEpoch} slots an epoch (warm-up {manifest.warmup}, first normal slot {manifest.firstNormalSlot})"

/-! ### Stake accounts as many as mainnet's, and an epoch's turn soon after

    ledger stakes STATE VALIDATORS STAKES [SLOTS_PER_EPOCH [SPREAD]]

adds VALIDATORS validators and STAKES stake accounts delegated to them to the store STATE (a copy: it is
changed in place), so that the turn of the epoch after the store's (`RunReplay.turn`) works out as many
rewards, over as many validators, as mainnet's does (about 1,200,000 over 1,300), and pays them over as many
blocks as mainnet's (4,096 a block, `Epoch.rewardsPerBlock`):

- each validator a vote account of 3,762 bytes in the present layout with a BLS key of its own and 10 SOL,
  enough to pay its admission (`turn` admits it), its last entry of credits for the store's epoch, so that
  its stakers earn;
- each stake account 200 bytes, delegated to one of them (spread unevenly), of 1 to 1,000 SOL: most of it
  active since the chain began, and in every hundred one activating in the store's epoch, one deactivating
  in it, ten deactivated long ago and three activated in the epoch before; its credits those its validator
  had before the epoch, so that each earns a reward (the activating one only has its credits noted);
- the manifest rewritten: the stake accounts among the bank's delegations (where `turn` finds them), the
  validators with their stake in each epoch's stakes, and the epoch schedule changed so that the epoch after
  the store's is the first normal one, of SLOTS_PER_EPOCH slots (default 8,192): the warm-up epochs before it
  stay as they were, the turn comes at the store's epoch's end (slot 480 on snapshot-444, 36 blocks after it),
  and the payout is not cut short (no more than a tenth of a normal epoch's slots).

With SPREAD (not 0), the stake accounts lie apart in the store, as mainnet's do among a billion others: each
followed in its shard's log by SPREAD bytes of a record that no index points to (which the store never reads), so
that each lies in a page of the store of its own; and the bank's delegations list them in a scattered order (not
the order of the logs), so that reading them in that order, as `turn` does, reads the store at random.

The store's lattice hash and capitalization stay as they were (replays start from them, and only their change
is checked); so do the sysvars, the epoch schedule's included (only the manifest's is read by replay). -/

/-- A validator's vote account data (3,762 bytes), as `voteData` makes it, but its 64 entries of credits (or
as many epochs as there are) ending at `epoch`, the last one `earned` more than the one before. -/
def voteDataAt (vote node : ByteArray) (seed : Nat) (slot epoch earned : UInt64) : ByteArray := Id.run do
  let mut b := Wire.putU32 (ByteArray.emptyWithCapacity 3762) 3
  b := ((b ++ node) ++ node) ++ vote ++ vote
  b := Wire.putU64 (Wire.putU16 (Wire.putU16 b 500) 10000) 0
  b := (b.push 1 ++ Sha256.hash vote) ++ (Sha256.hash node).extract 0 16
  b := Wire.putU64 b 31
  for k in [0:31] do
    b := Wire.putU32 (Wire.putU64 (b.push 0) (slot - 30 + k.toUInt64)) (31 - k).toUInt64
  b := Wire.putU64 (b.push 1) (slot - 40)
  b := Wire.putU64 (Wire.putU64 b 1) epoch ++ node
  let n : UInt64 := if epoch >= 63 then 64 else epoch + 1
  b := Wire.putU64 b n
  let mut total : UInt64 := 0
  for k in [0:n.toNat] do
    let before := total
    total := total + (if k.toUInt64 + 1 == n then earned else 400000 + ((k * 7919 + seed * 104729) % 30000).toUInt64)
    b := Wire.putU64 (Wire.putU64 (Wire.putU64 b (epoch + 1 - n + k.toUInt64)) total) before
  b := Wire.putU64 (Wire.putU64 b slot) 1764800000
  while b.size < 3762 do
    b := b.push 0
  return b

/-- What the vote account `voteDataAt` makes holds as its credits before the last epoch. -/
def creditsBefore (seed : Nat) (epoch : UInt64) : UInt64 := Id.run do
  let n : UInt64 := if epoch >= 63 then 64 else epoch + 1
  let mut total : UInt64 := 0
  for k in [0:n.toNat - 1] do
    total := total + 400000 + ((k * 7919 + seed * 104729) % 30000).toUInt64
  return total

/-- Where the manifest's epoch schedule is (slots an epoch, the leader schedule's offset, warm-up, the first
normal epoch and slot), found as `Snapshot.parse` finds it; `Wire.bad` if not. -/
def scheduleAt (b : ByteArray) : Nat := Id.run do
  if b.size < 64 then
    return Wire.bad
  let mut o := 8
  o := if Wire.u8 b o == 1 then o + 33 else o + 1
  o := Wire.adv b (Wire.skipVec b o 56) 8
  o := Wire.skipVec b o 16
  if !(Wire.ok o) || o + 72 > b.size then
    return Wire.bad
  o := Wire.skipVec b (o + 72) 16
  if !(Wire.ok o) || o + 41 > b.size then
    return Wire.bad
  o := o + 40
  o := if Wire.u8 b o == 1 then o + 9 else o + 1
  if o + 330 > b.size then
    return Wire.bad
  return o + 104 + 16 + 33 + 8 + 66

/-- A stake account's data (200 bytes): delegated to `voter`, `stake` of it, active from `activation` to
`deactivation`, its credits `credits`, staker and withdrawer `owner`. -/
def stakeData (owner voter : ByteArray) (rentReserve stake activation deactivation credits : UInt64) : ByteArray := Id.run do
  let mut b := Wire.putU64 (Wire.putU32 (ByteArray.emptyWithCapacity 200) 2) rentReserve
  b := (b ++ owner) ++ owner
  -- (no lockup)
  b := Sbpf.zeros b 48
  b := Wire.putU64 (Wire.putU64 (Wire.putU64 (b ++ voter) stake) activation) deactivation
  -- (the old warm-up rate, 0.25, then the credits, and no flags)
  b := Wire.putU64 (Wire.putU64 b 0x3FD0000000000000) credits
  return Sbpf.zeros b (200 - b.size)

/-- `ledger stakes STATE VALIDATORS STAKES [SLOTS_PER_EPOCH [SPREAD]]`. -/
def addStakes (stateDir : String) (count stakeCount : Nat) (slotsPerEpoch : UInt64) (spread : Nat) : IO Unit := do
  let state ← Sys.readFile s!"{stateDir}/state.json" 65536
  let shardCount := (RunBlock.number (RunBlock.jsonField state "shards" 0)).toNat
  let seed := Wire.u64 (Hex.decode (RunBlock.jsonField state "seed" 0)) 0
  let mfd ← Sys.openFile s!"{stateDir}/manifest.bin" 0
  let old ← Sys.readAt mfd 0 (← Sys.fileSize mfd).toNat
  Sys.close mfd
  let manifest := Snapshot.parse old
  if manifest.error != "" || shardCount == 0 || count == 0 then
    IO.println s!"{stateDir}: {manifest.error} (or no shards, or no validators asked for)"
    return
  let slot := manifest.slot
  let epoch := manifest.epoch
  let schedule := scheduleOf manifest
  if epoch >= manifest.firstNormalEpoch || !manifest.warmup then
    IO.println s!"{stateDir}: epoch {epoch} is not a warm-up epoch (the first normal one is {manifest.firstNormalEpoch}): the schedule cannot be changed so"
    return
  let turnAt := schedule.firstSlot (epoch + 1)
  let voteLamports : UInt64 := 10000000000
  let rentReserve : UInt64 := 2282880
  -- the validators
  let mut votes : Array ByteArray := Array.emptyWithCapacity count
  let mut voteDatas : Array ByteArray := Array.emptyWithCapacity count
  let mut before : Array UInt64 := Array.emptyWithCapacity count
  for k in [0:count] do
    let vote := keyOf s!"stake-vote {k}"
    let node := keyOf s!"stake-node {k}"
    -- (about 200 SOL earned by each validator's stakers in the epoch, as mainnet's do)
    let earned : UInt64 := 150000000000 + ((k * 7919) % 100).toUInt64 * 1000000000
    votes := votes.push vote
    voteDatas := voteDatas.push (voteDataAt vote node k slot epoch earned)
    before := before.push (creditsBefore k epoch)
  -- the stake accounts, each filed in its shard, and as the bank's delegations list them
  let mut perShard : Array ByteArray := Array.replicate shardCount ByteArray.empty
  let mut delegations := ByteArray.emptyWithCapacity (96 * stakeCount)
  let mut staked : Array UInt64 := Array.replicate count 0
  let owner := keyOf "stake owner"
  let mut kinds : Array Nat := Array.replicate 5 0
  for k in [0:stakeCount] do
    let key := keyOf s!"stake {k}"
    -- (spread unevenly: a few validators hold many more than the others)
    let v := if k % 3 == 0 then (k / 3) % (min count 40) else (k * 7919 + k / count) % count
    let stake : UInt64 := 1000000000 * (1 + ((k * 31) % 1000).toUInt64)
    let kind := k % 100
    let (activation, deactivation, which) : UInt64 × UInt64 × Nat :=
      if kind == 0 then (epoch, 0xFFFFFFFFFFFFFFFF, 1)
      else if kind == 1 then (0xFFFFFFFFFFFFFFFF, epoch, 2)
      else if kind < 12 then (0xFFFFFFFFFFFFFFFF, if epoch > 1 then 1 else 0, 3)
      else if kind < 15 && epoch >= 1 then (epoch - 1, 0xFFFFFFFFFFFFFFFF, 4)
      else (0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0)
    kinds := kinds.set! which (kinds[which]! + 1)
    let voter := votes[v]!
    let data := stakeData owner voter rentReserve stake activation deactivation before[v]!
    let lamports := stake + rentReserve + 1000000
    if which == 0 || which == 2 then
      staked := staked.set! v (staked[v]! + stake)
    -- (the delegation as the bank's stakes keep it: the voter, the stake, the epochs, the old rate)
    delegations := Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 ((delegations ++ key) ++ voter) stake) activation) deactivation) 0x3FD0000000000000
    let id := Accounts.shardOf key 0 shardCount
    let held := perShard[id]!
    perShard := perShard.set! id ByteArray.empty
    perShard := perShard.set! id (Wire.putU64 ((held ++ key) ++ data) lamports)
  -- (with SPREAD: listed in a scattered order, the `j`th the one `j` times a prime past them all, wrapped around)
  if spread != 0 then
    let mut scattered := ByteArray.emptyWithCapacity (96 * stakeCount)
    for j in [0:stakeCount] do
      let k := (j * 2147483647) % stakeCount
      scattered := delegations.copySlice (96 * k) scattered scattered.size 96
    delegations := scattered
  -- (and a record of SPREAD bytes, of an address of its own, that no index points to)
  let mut fill := keyOf "filler" ++ keyOf "filler owner"
  for _ in [0:spread] do
    fill := fill.push 0x5A
  let filler := Accounts.record fill 0 32 1 Accounts.noRent slot false 64 spread
  -- the validators, filed in their shards too, and as an epoch's stakes record them
  let mut entries := ByteArray.emptyWithCapacity (count * 3900)
  let mut added : UInt64 := 0
  let mut voteShard : Array (Array Nat) := Array.replicate shardCount (Array.emptyWithCapacity 0)
  for v in [0:count] do
    let vote := votes[v]!
    let data := voteDatas[v]!
    let stake := staked[v]!
    added := added + stake
    entries := Wire.putU64 (Wire.putU64 (Wire.putU64 (entries ++ vote) stake) voteLamports) data.size.toUInt64 ++ data
    entries := Wire.putU64 ((entries ++ Bank.voteProgram).push 0) 0xFFFFFFFFFFFFFFFF
    let at_ := Accounts.shardOf vote 0 shardCount
    voteShard := voteShard.set! at_ ((voteShard[at_]!).push v)
  for id in [0:shardCount] do
    let mut shard ← Accounts.Shard.openUpdate stateDir id seed
    let mut pending := ByteArray.emptyWithCapacity 67108864
    let mut filed := 0
    -- (the stake accounts as they were put by shard, 240 bytes each: the address, the data, the lamports;
    -- then the vote accounts)
    let mine := perShard[id]!
    let stakesHere := mine.size / 240
    let votesHere := voteShard[id]!
    for j in [0:stakesHere + votesHere.size] do
      let (buf, lamports) := if j < stakesHere then
          (((mine.extract (240 * j) (240 * j + 32)) ++ Bank.stakeProgram) ++ mine.extract (240 * j + 32) (240 * j + 232), Wire.u64 mine (240 * j + 232))
        else
          let v := votesHere[j - stakesHere]!
          ((votes[v]! ++ Bank.voteProgram) ++ voteDatas[v]!, voteLamports)
      let key := buf.extract 0 32
      let (entry, loc) ← shard.locate pending buf 0
      if entry == 0 || loc != Accounts.none_ then
        IO.println s!"{stateDir}: shard {id} cannot take {Base58.encode key}"
        return
      let r := Accounts.record buf 0 32 lamports Accounts.noRent slot false 64 (buf.size - 64)
      shard ← shard.point entry true (Accounts.Shard.keyOf r 0) (shard.flushed + pending.size.toUInt64)
      pending := pending ++ r
      if spread != 0 && j < stakesHere then
        pending := pending ++ filler
      filed := filed + 1
      if pending.size > 60000000 then
        shard ← shard.flush pending
        pending := ByteArray.emptyWithCapacity 67108864
    let fresh := s!"{stateDir}/index-{if id < 10 then "0" else ""}{id}.new"
    shard ← shard.closeTo pending fresh
    let moved ← if shard.failed then pure false else Sys.rename fresh (Accounts.Shard.path stateDir "index" id)
    if !moved then
      IO.println s!"{stateDir}: shard {id} could not be written"
      return
    IO.println s!"shard {id}: {filed} accounts filed"
  -- the manifest: the schedule, the bank's delegations, each epoch's stakes
  let at_ := scheduleAt old
  if !(Wire.ok at_) || at_ + 81 > old.size then
    IO.println s!"{stateDir}/manifest.bin: its epoch schedule could not be found"
    return
  let mut b := Sbpf.storeAt (Sbpf.storeAt (Sbpf.storeAt old at_ 8 slotsPerEpoch) (at_ + 17) 8 (epoch + 1)) (at_ + 25) 8 turnAt
  let (afterVotes, _, _) := Snapshot.voteAccounts b (at_ + 81) false
  if !(Wire.ok afterVotes) || afterVotes + 8 > b.size then
    IO.println s!"{stateDir}/manifest.bin: the bank's stakes could not be found"
    return
  let n := (Wire.u64 b afterVotes).toNat
  let listEnd := afterVotes + 8 + 96 * n
  b := (Wire.putU64 (b.extract 0 afterVotes) (n + stakeCount).toUInt64 ++ b.extract (afterVotes + 8) listEnd) ++ delegations ++ b.extract listEnd b.size
  match withVoters b entries count added with
  | none => IO.println s!"{stateDir}/manifest.bin: its epoch stakes could not be found"
  | some b2 =>
    let check := Snapshot.parse b2
    if check.error != "" then
      IO.println s!"the new manifest does not parse: {check.error}"
      return
    if !(← Sys.writeFileMode s!"{stateDir}/manifest.bin" b2 0x1a4) then
      IO.println s!"cannot write {stateDir}/manifest.bin"
      return
    for e in check.epochStakes do
      IO.println s!"epoch {e.epoch}: {e.voters.size} validators, {e.total} staked"
    IO.println s!"{check.stakeKeys.size / 32} delegations in the bank's stakes; {stakeCount} stake accounts added: {kinds[0]!} active, {kinds[1]!} activating, {kinds[2]!} deactivating, {kinds[3]!} deactivated, {kinds[4]!} activated in the epoch before"
    IO.println s!"slot {slot}, epoch {check.epoch}; the schedule now: {check.slotsPerEpoch} slots an epoch from epoch {check.firstNormalEpoch} at slot {check.firstNormalSlot} (warm-up {check.warmup}); the turn at slot {turnAt}, {turnAt - slot} slots after the store's"

def main : IO Unit := do
  let args ← RunProgram.args
  if args.size == 4 && RunProgram.part args 1 == "voters" then
    addVoters (RunProgram.part args 2) (RunBlock.number (RunProgram.part args 3)).toNat
    return
  if (args.size >= 5 && args.size <= 7) && RunProgram.part args 1 == "stakes" then
    addStakes (RunProgram.part args 2) (RunBlock.number (RunProgram.part args 3)).toNat (RunBlock.number (RunProgram.part args 4)).toNat
      (if args.size >= 6 then RunBlock.number (RunProgram.part args 5) else 8192)
      (if args.size == 7 then (RunBlock.number (RunProgram.part args 6)).toNat else 0)
    return
  if args.size < 3 then
    IO.println "ledger STATE OUT [BLOCKS [TRANSACTIONS [VOTES [CHECKS [HOT [BUSY]]]]]]  or  ledger voters STATE COUNT  or  ledger stakes STATE VALIDATORS STAKES [SLOTS_PER_EPOCH [SPREAD]]"
    return
  let stateDir := RunProgram.part args 1
  let out := RunProgram.part args 2
  let blocks := if args.size > 3 then (RunBlock.number (RunProgram.part args 3)).toNat else 120
  let perBlock := if args.size > 4 then (RunBlock.number (RunProgram.part args 4)).toNat else 380
  let voteEvery := if args.size > 5 then (RunBlock.number (RunProgram.part args 5)).toNat else 0
  let checks : UInt64 := if args.size > 6 then max 1 (min 64 (RunBlock.number (RunProgram.part args 6))) else 1
  let hot : UInt64 := if args.size > 7 then min 64 (RunBlock.number (RunProgram.part args 7)) else 0
  let busyCount : UInt64 := if args.size > 8 then max 1 (min 64 (RunBlock.number (RunProgram.part args 8))) else 8
  Sys.mkdir out
  -- ---- the store, as `leansol replay` opens it from a snapshot (no saved state)
  let state ← Sys.readFile s!"{stateDir}/state.json" 65536
  let shardCount := (RunBlock.number (RunBlock.jsonField state "shards" 0)).toNat
  let seed := Wire.u64 (Hex.decode (RunBlock.jsonField state "seed" 0)) 0
  let mut shards : Array Accounts.Shard := Array.emptyWithCapacity shardCount
  for id in [0:shardCount] do
    shards := shards.push (← Accounts.Shard.openRead stateDir id seed)
  let mfd ← Sys.openFile s!"{stateDir}/manifest.bin" 0
  let mut manifest := Snapshot.parse (← Sys.readAt mfd 0 (← Sys.fileSize mfd).toNat)
  Sys.close mfd
  if manifest.error != "" then
    IO.println s!"{stateDir}/manifest.bin: {manifest.error}"
    return
  let mut recent := ByteArray.emptyWithCapacity (40 * 512)
  for back in [0:151] do
    for k in [0:manifest.queue.size / 56] do
      if Wire.u64 manifest.queue (56 * k + 40) + 150 == manifest.lastHashIndex + back.toUInt64 then
        recent := recent ++ manifest.queue.extract (56 * k) (56 * k + 32)
  -- (the changes go to a log of their own, in OUT)
  Sys.mkdir s!"{out}/log"
  let log ← Accounts.Shard.create s!"{out}/log" 0 seed
  let mut world := World.over shards #[log] (Held.empty heldSlots)
  let featureSlots := Features.slots (← featureAccounts world) manifest.slot
  let regimes ← slotRegimes SlotTime.legacy world manifest
  manifest := { manifest with regimes := regimes }
  manifest := { manifest with inflationFrom := ← inflationFromIn world manifest }
  manifest := { manifest with inflation := inflationAfter manifest featureSlots manifest.slot }
  let machine := { Sbpf.Machine.create ⟨0, 0, 0, 0, 0⟩ 200000 with features := Features.setOf featureSlots }
  let mut c : Chain := ⟨manifest.slot, ByteArray.empty, 0, ByteArray.empty, manifest.hash, LtHash.ofBytes manifest.ltHash,
    manifest.blockhash, recent, manifest.capitalization, manifest.blockHeight, machine, manifest,
    LeaderSchedule.table manifest 1, LeaderSchedule.table manifest 2, Array.emptyWithCapacity 0, 0, ByteArray.empty,
    Array.emptyWithCapacity 0, Array.emptyWithCapacity 0, Array.emptyWithCapacity 0, manifest.lamportsPerSignature,
    manifest.signatureCount, Array.emptyWithCapacity 0, Array.emptyWithCapacity 0⟩
  let o := Options.plain
  -- ---- who pays: the richest identity, then the payers it funds
  let voters := (stakesOf manifest (epochOf manifest manifest.slot)).voters
  let mut source := ByteArray.empty
  let mut most : UInt64 := 0
  for v in voters do
    let a ← world.get v.node
    if a.owner == Sbpf.systemProgram && a.lamports > most then
      source := v.node
      most := a.lamports
  -- (each payer gets a share of what it holds, at most 1 SOL)
  let fund := min 1000000000 (most / 300)
  if fund < 500000000 then
    IO.println s!"no identity holds 150 SOL to fund the payers (the richest {most} lamports)"
    return
  let payers := keysOf "payer" 256
  let others := keysOf "recipient" 3000
  let busy := keysOf "busy" busyCount.toNat
  let readOnly := keysOf "read" 400
  let leadSeed := Sha256.hash "a ledger for timing".toUTF8
  let leadKey := Ed25519.publicKey leadSeed
  let said := Sha256.hash "a message".toUTF8
  let check := verify leadKey (Ed25519.sign leadSeed leadKey said) said
  -- (each block's slot, id and the root of its last set of shreds, for the next to chain on)
  let mut chained := Sbpf.zeros ByteArray.empty 32
  let mut ids : Array (UInt64 × ByteArray) := Array.emptyWithCapacity blocks
  let mut rng : UInt64 := 0x9E3779B97F4A7C15
  let mut nonce : UInt64 := 0
  let mut at_ : UInt64 := 0
  for b in [0:blocks] do
    let slot := c.slot + 1
    let mut txs : Array Tx.Transaction := Array.emptyWithCapacity perBlock
    if b == 0 then
      for p in payers do
        txs := txs.push (txOf source #[transfer source p fund] c.latest)
    else
      for _ in [0:perBlock] do
        let mut picks : Array ByteArray := Array.emptyWithCapacity 3
        for _ in [0:3] do
          rng := rng ^^^ (rng <<< 13)
          rng := rng ^^^ (rng >>> 7)
          rng := rng ^^^ (rng <<< 17)
          picks := picks.push (if picks.size == 0 then payers[(rng % 256).toNat]!
            else if rng % 7 == 0 then busy[((rng >>> 8) % busyCount).toNat]! else others[((rng >>> 8) % 3000).toNat]!)
        -- (and as many accounts more, read-only, as mainnet's transactions name: about 20, of 400)
        let mut read : Array ByteArray := Array.emptyWithCapacity 20
        for _ in [0:20] do
          rng := rng ^^^ (rng <<< 13)
          rng := rng ^^^ (rng >>> 7)
          rng := rng ^^^ (rng <<< 17)
          read := read.push readOnly[(rng % 400).toNat]!
        nonce := nonce + 1
        let payer := picks[0]!
        -- (CHECKS checks in all; HOT if it pays a busy recipient)
        let mut paysBusy := false
        for k in busy do
          if k == picks[1]! || k == picks[2]! then
            paysBusy := true
        let many := if hot != 0 && paysBusy then hot else checks
        let mut instructions : Array Tx.Instruction := Array.emptyWithCapacity (many.toNat + 3)
        for _ in [0:many.toNat] do
          instructions := instructions.push check
        instructions := (instructions.push (naming (transfer payer picks[1]! (900000 + nonce)) read)).push (transfer payer picks[2]! 900000)
        -- (into a vote account: in the last transaction of every VOTES-th block, the first of the block after)
        let last := txs.size + 1 == perBlock
        if voteEvery != 0 && voters.size != 0 && ((b % voteEvery == 0 && last) || (b % voteEvery == 1 && txs.size == 0)) then
          instructions := instructions.push (transfer payer (voters[b % voters.size]!).vote 1000)
        txs := txs.push (txOf payer instructions c.latest)
    let mut offered : Array ByteArray := Array.emptyWithCapacity txs.size
    for tx in txs do
      offered := offered.push tx.serialize
    -- (the footer: everyone voted for the block eight back and made the parent final, once there are such)
    let back := ids.size
    let certs := if back >= 8 then
        certsOf voters.size (ids[back - 1]!).1 (ids[back - 1]!).2 (ids[back - 8]!).1 (ids[back - 8]!).2
      else certsOf 0 0 ByteArray.empty 0 ByteArray.empty
    let start := Stream.start leadSeed leadKey slot c.slot 1 offered (Array.emptyWithCapacity 0)
    let parentClock ← ({ world with below := c.layers, top := Held.empty 16 } : World).get nanosecondClock
    at_ := (if at_ == 0 then Wire.u64 parentClock.data 0 else at_) + 200000000
    let (w, r) ← lead world c o { start with deadline := 0 } chained at_ certs
    if r.error != "" || r.kept.size != txs.size then
      IO.println s!"slot {slot}: {r.error} ({r.kept.size} of {txs.size} transactions went in)"
      return
    let data := r.stream.data
    let _ ← Sys.writeFileMode s!"{out}/{slot}.block" (RunBlock.pack { Block.failed "" with leader := leadKey } c.latest chained data) 0x1a4
    chained := if hd : 0 < data.size then Block.rootOf data[data.size - 1] else ByteArray.empty
    ids := ids.push (slot, w.id)
    IO.println s!"slot {slot}: {txs.size} transactions, {r.signatures} signatures, bank hash {Base58.encode r.chain.bankHash}"
    -- (final at once: what it changed joins the world)
    if h : 0 < r.chain.layers.size then
      world := world.settle r.chain.layers[0]
    c := { r.chain with layers := Array.emptyWithCapacity 0 }
    if world.full then
      world ← world.save c.slot
