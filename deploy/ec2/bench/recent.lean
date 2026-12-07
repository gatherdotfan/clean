import RunReplay

/-! What finding a transaction's accounts among those held costs (`RunReplay.World.recent`, which `gather`
calls for every address of every transaction), on held tables the size mainnet's catch-up has.

    recent [FILLER [ROUNDS [LAYERS]]]      (defaults 800000 12 0; run from the repository's root)

The addresses are those of a real mainnet block (tests/blocks/mainnet-474319150.block), in its order: those
each transaction names, and for each address table it uses as many addresses as it takes from it. Those
named by at least 4 transactions (programs, sysvars, the busiest pools) are the same in every round; every
other address is a new one in each of ROUNDS rounds, as the next block's are. Before the rounds, `held`
gets FILLER accounts of random addresses (mainnet's catch-up held 400,000 to 1,200,000), with nine in ten
of every round's addresses among them. LAYERS blocks not yet final (`below`) hold 3,000 accounts each.

Each round, as `step` does: a new `top`; every address looked up in turn (`World.recent`); one not found is
read (here: taken as absent) and kept, and each the transaction may write is kept changed (`World.keep`).
Between rounds 256 MiB are read, so that what is held is not left in the cache as it would not be after
the rest of a block's work. Prints the time of each round, the median and the spread, nanoseconds per
lookup, and a digest of everything found (the same for any build that finds the same). -/

def blockFile : String := "tests/blocks/mainnet-474319150.block"

/-- The transactions of the block. -/
def transactions : IO (Array Tx.Transaction) := do
  let file ← IO.FS.readBinFile blockFile
  let mut shreds : Array ByteArray := Array.emptyWithCapacity 512
  for i in [0:(file.size - 104) / Shred.dataPayload] do
    shreds := shreds.push (file.extract (104 + Shred.dataPayload * i) (104 + Shred.dataPayload * (i + 1)))
  let mut txs : Array Tx.Transaction := Array.emptyWithCapacity 2048
  for batch in Block.batches shreds do
    if Wire.u64 batch 0 != 0 then
      match Entry.parseBatch batch with
      | none => pure ()
      | some entries =>
        for e in entries do
          let mut o := e.start
          for _ in [0:e.count] do
            let (tx, next) := Tx.parseAt batch o
            o := next
            txs := txs.push tx
  return txs

/-- An address of the table `table`'s entry `index` (the tables themselves are not at hand: a random one). -/
def tableKey (table : ByteArray) (index : UInt8) : ByteArray := Sha256.hash (table.push index)

/-- A transaction's addresses, and whether it may write each: those it names, then those it takes from tables. -/
def addresses (tx : Tx.Transaction) : Array (ByteArray × Bool) := Id.run do
  let msg := tx.message
  let mut out : Array (ByteArray × Bool) := Array.emptyWithCapacity (msg.keys.size + 16)
  for hk : i in [0:msg.keys.size] do
    let w := if i < msg.signers then i < msg.signers - msg.readonlySigned else i < msg.keys.size - msg.readonlyUnsigned
    out := out.push (msg.keys[i]'hk.upper, w)
  for l in msg.lookups do
    for hb : j in [0:l.writable.size] do
      out := out.push (tableKey l.table (l.writable[j]'hb.upper), true)
    for hb : j in [0:l.readonly.size] do
      out := out.push (tableKey l.table (l.readonly[j]'hb.upper), false)
  return out

/-- How many of `txs` name each address (by a table of the addresses seen, in order). -/
def counts (txs : Array (Array (ByteArray × Bool))) : Array ByteArray × Array Nat := Id.run do
  let mut keys : Array ByteArray := Array.emptyWithCapacity 8192
  let mut n : Array Nat := Array.emptyWithCapacity 8192
  let mut slots : Array UInt64 := Array.replicate 65536 0
  for t in txs do
    for p in t do
      let k := p.1
      let at_ := Sbpf.keyAt slots keys k
      if at_ < n.size then
        n := n.set! at_ ((n[at_]!) + 1)
      else
        slots := Sbpf.keyLink slots keys k keys.size
        keys := keys.push k
        n := n.push 1
  return (keys, n)

/-- The address `k` has in round `r`: the same if it is a busy one, else a new one. -/
def inRound (busy : Array UInt64) (busyKeys : Array ByteArray) (k : ByteArray) (r : Nat) : ByteArray :=
  if Sbpf.keyAt busy busyKeys k != Sbpf.notFound then k else Sha256.hash ((k.push r.toUInt8).push (r / 256).toUInt8)

def tokenOwner : ByteArray := Base58.decode "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"

def accountOf (key : ByteArray) (i : Nat) : Sbpf.Account :=
  ⟨key, tokenOwner, (i * 2039280 + 890880).toUInt64, Fast.zeroed 165 165, false⟩

def randomKey (i : Nat) : ByteArray := Sha256.hash (Wire.putU64 (ByteArray.emptyWithCapacity 8) (i.toUInt64 + 0x5EED00000000))

/-- Whether an address of a round is not held (one in ten). -/
def unheld (k : ByteArray) : Bool := Wire.u8 k 31 % 10 == 0

/-- The median of `xs` (insertion sort: there are few). -/
def median (xs : Array UInt64) : UInt64 := Id.run do
  let mut s : Array UInt64 := Array.emptyWithCapacity xs.size
  for x in xs do
    let mut i := s.size
    s := s.push x
    while i > 0 && s[i - 1]! > x do
      s := s.set! i (s[i - 1]!)
      i := i - 1
    s := s.set! i x
  return s[s.size / 2]!

def least (xs : Array UInt64) : UInt64 := Id.run do
  let mut m : UInt64 := 0xFFFFFFFFFFFFFFFF
  for x in xs do
    if x < m then
      m := x
  return m

def most (xs : Array UInt64) : UInt64 := Id.run do
  let mut m : UInt64 := 0
  for x in xs do
    if x > m then
      m := x
  return m

def mix (h v : UInt64) : UInt64 := (h ^^^ v) * 0x100000001B3

/-- Reads `b` a cache line at a time. -/
def sweep (b : ByteArray) : UInt64 := Id.run do
  let mut s : UInt64 := 0
  for i in [0:b.size / 64] do
    s := s + Wire.u64 b (64 * i)
  return s

def main : IO Unit := do
  let argc ← Sys.argc
  let filler := if argc > 1 then (← Sys.arg 1).toNat! else 800000
  let rounds := if argc > 2 then (← Sys.arg 2).toNat! else 12
  let layers := if argc > 3 then (← Sys.arg 3).toNat! else 0
  let txs ← transactions
  let mut perTx : Array (Array (ByteArray × Bool)) := Array.emptyWithCapacity txs.size
  for tx in txs do
    perTx := perTx.push (addresses tx)
  let (distinct, n) := counts perTx
  let mut busyKeys : Array ByteArray := Array.emptyWithCapacity 1024
  let mut busy : Array UInt64 := Array.replicate 8192 0
  for hk : i in [0:distinct.size] do
    if (if h : i < n.size then n[i] else 0) >= 4 then
      busy := Sbpf.keyLink busy busyKeys (distinct[i]'hk.upper) busyKeys.size
      busyKeys := busyKeys.push (distinct[i]'hk.upper)
  let mut lookups := 0
  for t in perTx do
    lookups := lookups + t.size
  -- every round's addresses, nine in ten of them held, spread among the filler
  let mut roundKeys : Array ByteArray := Array.emptyWithCapacity (rounds * distinct.size)
  for r in [0:rounds] do
    for k in distinct do
      let k2 := inRound busy busyKeys k r
      if !unheld k2 && (r == 0 || Sbpf.keyAt busy busyKeys k == Sbpf.notFound) then
        roundKeys := roundKeys.push k2
  let mut held := RunReplay.Held.empty RunReplay.heldSlots
  let every := if roundKeys.size == 0 then filler + 1 else filler / roundKeys.size + 1
  let mut next := 0
  for i in [0:filler] do
    held := held.keep (accountOf (randomKey i) i) (i % 3 == 0) ByteArray.empty
    if i % every == 0 && next < roundKeys.size then
      held := held.keep (accountOf (roundKeys[next]!) i) false ByteArray.empty
      next := next + 1
  for hk : j in [next:roundKeys.size] do
    held := held.keep (accountOf (roundKeys[j]'hk.upper) j) false ByteArray.empty
  let mut below : Array RunReplay.Held := Array.emptyWithCapacity layers
  for l in [0:layers] do
    let mut h := RunReplay.Held.empty 16384
    for i in [0:3000] do
      h := h.keep (accountOf (randomKey (filler + 3000 * l + i)) i) true ByteArray.empty
    below := below.push h.seal
  let base : RunReplay.World :=
    { RunReplay.World.over (Array.emptyWithCapacity 0) (Array.emptyWithCapacity 0) held with below := below, top := RunReplay.Held.empty 16 }
  IO.println s!"{txs.size} transactions, {lookups} lookups a round, {distinct.size} addresses ({busyKeys.size} busy); held {base.held.accounts.size} accounts in {base.held.slots.size} slots, {layers} layers below"
  let evict := Fast.zeroed (256 * 1024 * 1024) 0
  let mut times : Array UInt64 := Array.emptyWithCapacity rounds
  let mut digest : UInt64 := 0xCBF29CE484222325
  let mut sunk : UInt64 := 0
  for r in [0:rounds] do
    -- (the round's addresses, worked out before it is timed)
    let mut keysNow : Array (Array ByteArray) := Array.emptyWithCapacity perTx.size
    for t in perTx do
      let mut ks : Array ByteArray := Array.emptyWithCapacity t.size
      for p in t do
        ks := ks.push (inRound busy busyKeys p.1 r)
      keysNow := keysNow.push ks
    sunk := sunk + sweep evict
    let t0 ← Sys.nowUs
    let mut world : RunReplay.World := { base with top := RunReplay.Held.empty 16384 }
    let mut absent := 0
    for hi : i in [0:perTx.size] do
      let t := perTx[i]'hi.upper
      let ks := keysNow[i]!
      for hj : j in [0:t.size] do
        let writable := (t[j]'hj.upper).2
        let k := ks[j]!
        let mut a := RunReplay.absent k
        match world.recent k with
        | some found => a := found
        | none =>
          absent := absent + 1
          world := world.keep a false
        digest := mix digest a.lamports
        if writable then
          world := world.keep { a with lamports := a.lamports + 1 } true
    let t1 ← Sys.nowUs
    times := times.push (t1 - t0)
    digest := mix (mix digest absent.toUInt64) world.top.accounts.size.toUInt64
  let med := median times
  let lo := least times
  let hi := most times
  IO.println s!"rounds {rounds}: median {med} us, min {lo} us, max {hi} us, spread {(hi - lo) * 1000 / (if med == 0 then 1 else med)}/1000; {med * 1000 / (if lookups == 0 then 1 else lookups.toUInt64)} ns a lookup (with its keeps)"
  let mut line := "times"
  for x in times do
    line := line ++ s!" {x}"
  IO.println line
  IO.println s!"digest {digest} ({sunk % 2})"
