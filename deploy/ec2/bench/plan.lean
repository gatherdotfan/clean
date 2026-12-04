import Parallel
import Solana.Block
import Crypto.Sha256
import Sys

/-! What planning a block costs the executor before it sends anything (`RunReplay.step`): `Parallel.plan`
(which transactions wait for which, where each account is, and the last that may write each), then
`Parallel.tableWriters`. In ns per block, for:

- `fixture`: the 183 transactions of `tests/blocks/mainnet-474319150.block`, their accounts as
  `RunReplay.usesOf` gives them, the addresses their tables hold made up;
- `synthetic`: 1,000 transactions of 32 accounts each. 70% take two address tables (out of 100). Each has a
  fee payer of its own or a busy one's (out of 600), 3 programs (out of 30, a few called by most), 6 busy
  accounts (out of 300, mostly the same few, 60% written) and 21 or 23 others (out of 20,000, 40% written);
- `small`: the fixture's first 8 transactions.

Everything `plan` and `tableWriters` give is hashed into `digest`, which must be the same before and after a
change, and the last writers `plan` gives must be those found from its places (`lastWritersOf`).

    build/leanc -I rt -I lib -I client -o build/bench-plan deploy/ec2/bench/plan.lean
    taskset -c 3 build/bench-plan [rounds] [only case 1, 2 or 3] -/

/-- A number for each address (its first 16 bytes mixed). -/
def mixOf (k : ByteArray) : UInt64 :=
  let x := (Wire.u64 k 0 ^^^ (Wire.u64 k 8 * 0x9E3779B97F4A7C15)) * 0xBF58476D1CE4E5B9
  x ^^^ (x >>> 31)

/-- `n` bytes made from `seed`. -/
def bytesOf (seed : UInt64) (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (n + 8)
  let mut x := seed ||| 1
  while b.size < n do
    x := x ^^^ (x <<< 13)
    x := x ^^^ (x >>> 7)
    x := x ^^^ (x <<< 17)
    b := Wire.putU64 b x
  return b.extract 0 n

/-- A transaction's uses, as `RunReplay.usesOf` finds them, with made-up tables. -/
def usesOf (tx : Tx.Transaction) : Array (ByteArray × Bool) := Id.run do
  let msg := tx.message
  let mut keys := msg.keys
  let mut writable : Array Bool := Array.emptyWithCapacity (keys.size + 8)
  for i in [0:keys.size] do
    writable := writable.push (if i < msg.signers then i < msg.signers - msg.readonlySigned else i < keys.size - msg.readonlyUnsigned)
  let mut uses : Array (ByteArray × Bool) := Array.emptyWithCapacity (keys.size + 8)
  for pass in [0:2] do
    for l in msg.lookups do
      let table := bytesOf (mixOf l.table) (56 + 32 * 256)
      if pass == 0 then
        uses := uses.push (l.table, false)
      for index in (if pass == 0 then l.writable else l.readonly) do
        let at_ := 56 + 32 * index.toNat
        if at_ + 32 <= table.size then
          keys := keys.push (table.extract at_ (at_ + 32))
          writable := writable.push (pass == 0)
  let mut loaderPresent := false
  for key in keys do
    if key == Sbpf.loaderId then
      loaderPresent := true
  for ix in msg.instructions do
    if h : !loaderPresent ∧ ix.program < writable.size then
      writable := writable.set ix.program false h.2
  for hk : k in [0:keys.size] do
    uses := uses.push (keys[k], Bank.writableAt writable k && !(Bank.reserved keys[k]))
  return uses

def next (x : UInt64) : UInt64 :=
  let a := x ^^^ (x <<< 13)
  let b := a ^^^ (a >>> 7)
  b ^^^ (b <<< 17)

/-- The synthetic block: its uses, and how many tables each transaction takes. -/
def synthetic : Array (Array (ByteArray × Bool)) × Array Nat := Id.run do
  let mut uses : Array (Array (ByteArray × Bool)) := Array.emptyWithCapacity 1000
  let mut lookups : Array Nat := Array.emptyWithCapacity 1000
  let mut x : UInt64 := 0x1234567
  for i in [0:1000] do
    let mut u : Array (ByteArray × Bool) := Array.emptyWithCapacity 32
    x := next x
    let tables := if x % 10 < 7 then 2 else 0
    for _ in [0:tables] do
      x := next x
      u := u.push (bytesOf (1000000 + x % 100) 32, false)
    x := next x
    -- the fee payer: one of 600 busy ones half the time
    u := u.push (bytesOf (if x % 2 == 0 then 2000000 + (x >>> 8) % 600 else 3000000 + i.toUInt64) 32, true)
    for _ in [0:3] do
      x := next x
      let r := (x >>> 8) % 30
      u := u.push (bytesOf (4000000 + r * r / 30) 32, false)
    for _ in [0:6] do
      x := next x
      let r := (x >>> 8) % 300
      u := u.push (bytesOf (5000000 + r * r / 300) 32, x % 10 < 6)
    while u.size < 32 do
      x := next x
      u := u.push (bytesOf (6000000 + (x >>> 8) % 20000) 32, x % 10 < 4)
    uses := uses.push u
    lookups := lookups.push tables
  return (uses, lookups)

/-- For each place, one more than the last transaction that may write it (0: none), from the places. -/
def lastWritersOf (uses : Array (Array (ByteArray × Bool))) (places : Array (Array Nat)) (size : Nat) : Array UInt64 := Id.run do
  let mut last : Array UInt64 := Array.replicate size 0
  for hi : i in [0:uses.size] do
    let mine := if h : i < places.size then places[i] else Array.emptyWithCapacity 0
    for hj : j in [0:uses[i].size] do
      if uses[i][j].2 then
        let p := if h : j < mine.size then mine[j] else last.size
        if h : p < last.size then
          last := last.set p (i.toUInt64 + 1) h
  return last

/-- What the executor plans for a block (as `RunReplay.step` does). -/
def planned (uses : Array (Array (ByteArray × Bool))) (lookups : Array Nat) :
    Array (Array Nat) × Array (Array Nat) × Array ByteArray × Array Bool × Array UInt64 :=
  let (deps, places, firsts, last) := Parallel.plan uses
  (deps, places, firsts, Parallel.tableWriters uses places lookups firsts.size, last)

def same (a b : Array UInt64) : Bool := Id.run do
  if a.size != b.size then
    return false
  for hi : i in [0:a.size] do
    if a[i] != (if h : i < b.size then b[i] else 0) then
      return false
  return true

def nats (b : ByteArray) (xs : Array Nat) : ByteArray := Id.run do
  let mut out := Wire.putU64 b xs.size.toUInt64
  for x in xs do
    out := Wire.putU64 out x.toUInt64
  return out

def bytesOfPlan (p : Array (Array Nat) × Array (Array Nat) × Array ByteArray × Array Bool × Array UInt64) : ByteArray := Id.run do
  let (deps, places, firsts, tables, last) := p
  let mut b := ByteArray.empty
  for d in deps do
    b := nats b d
  for x in places do
    b := nats b x
  for f in firsts do
    b := Wire.putU64 b f.size.toUInt64 ++ f
  for t in tables do
    b := b.push (if t then 1 else 0)
  for w in last do
    b := Wire.putU64 b w
  return b

/-- `xs` in order. -/
def sorted (xs : Array UInt64) : Array UInt64 := Id.run do
  let mut out : Array UInt64 := Array.emptyWithCapacity xs.size
  for x in xs do
    let mut next : Array UInt64 := Array.emptyWithCapacity (out.size + 1)
    let mut put := false
    for y in out do
      if !put && x < y then
        next := next.push x
        put := true
      next := next.push y
    out := if put then next else next.push x
  return out

def median (xs : Array UInt64) : UInt64 :=
  let s := sorted xs
  if h : s.size / 2 < s.size then s[s.size / 2] else 0

/-- Command-line argument `i` as a number, or `default`. -/
def argNat (i : Nat) (default : Nat) : IO Nat := do
  if (← Sys.argc) <= i then
    return default
  let s := (← Sys.arg i).toUTF8
  let mut n := 0
  for c in s do
    if c >= 48 && c <= 57 then
      n := 10 * n + (c - 48).toNat
  return if n == 0 then default else n

def main : IO Unit := do
  let rounds ← argNat 1 200
  -- (only this case, 1 to 3, timed: for counting instructions)
  let only ← argNat 2 0
  let file ← IO.FS.readBinFile "tests/blocks/mainnet-474319150.block"
  let txs := (Block.contents (Block.savedShreds file)).transactions
  let mut fixture : Array (Array (ByteArray × Bool)) := Array.emptyWithCapacity txs.size
  let mut fixtureCopy : Array (Array (ByteArray × Bool)) := Array.emptyWithCapacity txs.size
  let mut fixtureLookups : Array Nat := Array.emptyWithCapacity txs.size
  let mut small : Array (Array (ByteArray × Bool)) := Array.emptyWithCapacity 8
  let mut smallCopy : Array (Array (ByteArray × Bool)) := Array.emptyWithCapacity 8
  let mut smallLookups : Array Nat := Array.emptyWithCapacity 8
  for tx in txs do
    fixture := fixture.push (usesOf tx)
    fixtureCopy := fixtureCopy.push (usesOf tx)
    fixtureLookups := fixtureLookups.push tx.message.lookups.size
    if small.size < 8 then
      small := small.push (usesOf tx)
      smallCopy := smallCopy.push (usesOf tx)
      smallLookups := smallLookups.push tx.message.lookups.size
  let (made, madeLookups) := synthetic
  let (madeCopy, _) := synthetic
  let mut digest := Sha256.hash ByteArray.empty
  let mut out := ""
  for case_ in [0:3] do
    let name := if case_ == 0 then "fixture" else if case_ == 1 then "synthetic" else "small"
    let uses := if case_ == 0 then fixture else if case_ == 1 then made else small
    -- (two copies of the input, used in turn, so that nothing is computed once for every round)
    let copy := if case_ == 0 then fixtureCopy else if case_ == 1 then madeCopy else smallCopy
    let lookups := if case_ == 0 then fixtureLookups else if case_ == 1 then madeLookups else smallLookups
    let p := planned uses lookups
    let (_, places, firsts, _, last) := p
    if !(same last (lastWritersOf uses places firsts.size)) then
      IO.println s!"{name}: the last writers differ from those the places give"
    digest := Sha256.hash (digest ++ bytesOfPlan p)
    let mut total := 0
    for u in uses do
      total := total + u.size
    let mut times : Array UInt64 := Array.emptyWithCapacity rounds
    let mut sum := 0
    -- (a small block planned 100 times a round, the clock counting microseconds)
    let times_ := if case_ == 2 then 100 else 1
    for r in [0:(if only == 0 || only == case_ + 1 then rounds else 0)] do
      let t0 ← Sys.nowUs
      for k in [0:times_] do
        let (deps, _, _, tables, _) := planned (if (r + k) % 2 == 0 then uses else copy) lookups
        sum := sum + deps.size + tables.size
      let t1 ← Sys.nowUs
      times := times.push (1000 * (t1 - t0) / times_.toUInt64)
    out := out ++ s!"{name}: {uses.size} transactions, {total} uses: plan+tableWriters median {median times} ns ({sum})\n"
  IO.print out
  IO.println s!"digest {Base58.encode digest}"
