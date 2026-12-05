import RunReplay

/-! A ledger of blocks with many transactions, for timing `leansol replay` end to end offline.

    ledger STATE OUT [BLOCKS [TRANSACTIONS]]     (defaults 120 380)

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

def main : IO Unit := do
  let args ← RunProgram.args
  if args.size < 3 then
    IO.println "ledger STATE OUT [BLOCKS [TRANSACTIONS]]"
    return
  let stateDir := RunProgram.part args 1
  let out := RunProgram.part args 2
  let blocks := if args.size > 3 then (RunBlock.number (RunProgram.part args 3)).toNat else 120
  let perBlock := if args.size > 4 then (RunBlock.number (RunProgram.part args 4)).toNat else 380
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
  let mut world : World := ⟨shards, #[log], Held.empty heldSlots, Array.emptyWithCapacity 0, Held.empty 1024, ByteArray.empty⟩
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
  let o : Options := ⟨false, false, false, false, Sbpf.notFound, 0, 0, false, "", StatusCache.empty, SlotTime.legacy⟩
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
        txs := txs.push (txOf payer #[check, naming (transfer payer picks[1]! (900000 + nonce)) read,
          transfer payer picks[2]! 900000] c.latest)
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
