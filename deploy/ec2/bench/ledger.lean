import RunReplay

/-! A ledger of blocks with many transactions, for timing `leansol replay` end to end offline.

    ledger STATE OUT [BLOCKS [TRANSACTIONS [VOTES]]]     (defaults 120 380 0)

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

def main : IO Unit := do
  let args ← RunProgram.args
  if args.size == 4 && RunProgram.part args 1 == "voters" then
    addVoters (RunProgram.part args 2) (RunBlock.number (RunProgram.part args 3)).toNat
    return
  if args.size < 3 then
    IO.println "ledger STATE OUT [BLOCKS [TRANSACTIONS [VOTES]]]  or  ledger voters STATE COUNT"
    return
  let stateDir := RunProgram.part args 1
  let out := RunProgram.part args 2
  let blocks := if args.size > 3 then (RunBlock.number (RunProgram.part args 3)).toNat else 120
  let perBlock := if args.size > 4 then (RunBlock.number (RunProgram.part args 4)).toNat else 380
  let voteEvery := if args.size > 5 then (RunBlock.number (RunProgram.part args 5)).toNat else 0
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
  let mut world : World := ⟨shards, #[log], Held.empty heldSlots, Array.emptyWithCapacity 0, Held.empty 1024, ByteArray.empty, AccountCache.off⟩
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
    manifest.signatureCount⟩
  let o : Options := ⟨false, false, false, false, Sbpf.notFound, 0, 0, false, "", StatusCache.empty, SlotTime.legacy, Parallel.programCacheDefault⟩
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
  let busy := keysOf "busy" 8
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
            else if rng % 7 == 0 then busy[((rng >>> 8) % 8).toNat]! else others[((rng >>> 8) % 3000).toNat]!)
        -- (and as many accounts more, read-only, as mainnet's transactions name: about 20, of 400)
        let mut read : Array ByteArray := Array.emptyWithCapacity 20
        for _ in [0:20] do
          rng := rng ^^^ (rng <<< 13)
          rng := rng ^^^ (rng >>> 7)
          rng := rng ^^^ (rng <<< 17)
          read := read.push readOnly[(rng % 400).toNat]!
        nonce := nonce + 1
        let payer := picks[0]!
        let mut instructions := #[check, naming (transfer payer picks[1]! (900000 + nonce)) read, transfer payer picks[2]! 900000]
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
