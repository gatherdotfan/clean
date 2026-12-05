import Sys
import Solana.Alpenglow

/-! What checking a footer's certificate that a block is final costs (`Alpenglow.finalProven`, which
`RunReplay` calls for each footer it relies on at the tip), on a mainnet-sized set of validators, and whether
the verdicts stay the same.

    certs [ROUNDS [WHAT]]      (defaults 20 all)

The validators: 1,300 with stake, shaped like mainnet's (stake falling as 1/(rank + 25): a few large, a long
tail), each with a BLS key made here from a secret of its own (`generator` times it). Their sum and stakes are
`Alpenglow.signers`, as `RunReplay.signersFor` makes them once an epoch.

A certificate is signed as validators sign: each signer's signature of the vote is the message's point times
its secret, and the aggregate is their sum (made here as the point times the sum of the secrets, which is the
same point). Two shapes, as footers carry them:
- fast: one aggregate, nine in ten of the validators voting for the block (four fifths of the stake are needed);
- slow: two aggregates, eight in ten voting that the slot is final and three in four for the block.

First the check (WHAT `all` or `check`): the verdicts of `finalProven` and the stake `signedStake` finds, for
good certificates and bad ones (a signature of another block or another shred version, a bitmap naming one
validator more or one fewer, a signature changed by a byte or not in the group, a rank nobody has, too little
stake, the point at infinity), each printed, then a digest of them all, to compare two builds by.

Then the timing (WHAT `all`): ROUNDS rounds of 8 fast and 8 slow certificates, each for a slot of its own.
Prints microseconds per certificate, fast and slow, best and median of the rounds. WHAT `fast` or `slow`
times only those, without the check (for `perf stat`). WHAT `parts` times the steps of one fast check:
adding up the keys, reading the signature, the message's point, the Miller loop, the final power.
WHAT `epoch` times `Alpenglow.signers` (reading 1,300 keys), which happens once an epoch. WHAT `field` times
the arithmetic underneath (`fmul`, `fadd`, `fsub`, a product of pairs, `mul12`) in nanoseconds an operation.

    build/leanc -I rt -I lib -I client -o build/bench-certs deploy/ec2/bench/certs.lean -/

open Bls12381

/-- splitmix64. -/
def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

def count : Nat := 1300

def secretOf (k : Nat) : UInt64 := (mix (k.toUInt64 + 77) >>> 1) ||| 1

def stakeOf (k : Nat) : UInt64 := 30000000000000000 / (k.toUInt64 + 25)

/-- A bitmap naming these ranks, of `n`. -/
def bitmapOf (ranks : Array Nat) (n : Nat) : ByteArray := Id.run do
  let mut b := Fast.pushZeros (Fast.push16 (ByteArray.empty.push 0) n.toUInt64) ((n + 7) / 8)
  for r in ranks do
    b := b.set! (3 + r / 8) (b[3 + r / 8]! ||| (1 <<< (r % 8).toUInt8))
  return b

/-- The ranks that sign, each with chance `per` in 1000, drawn from `seed`. -/
def drawn (seed : UInt64) (per : UInt64) : Array Nat := Id.run do
  let mut out : Array Nat := Array.emptyWithCapacity count
  for k in [0:count] do
    if mix (seed * 7919 + k.toUInt64) % 1000 < per then
      out := out.push k
  return out

/-- The first rank `ranks` leaves out (`ranks` ascending). -/
def outside (ranks : Array Nat) : Nat := Id.run do
  let mut k := 0
  for r in ranks do
    if r == k then
      k := k + 1
  return k

/-- The aggregate signature of `message` by these ranks, compressed. -/
def signed (message : ByteArray) (ranks : Array Nat) : ByteArray := Id.run do
  let mut lo : UInt64 := 0
  let mut hi : UInt64 := 0
  for r in ranks do
    let s := secretOf r
    let t := lo + s
    hi := hi + (if t < lo then 1 else 0)
    lo := t
  return ((hashToCurve message Alpenglow.voteDomain).scale #[lo, hi]).toBytes true

/-- A footer's certificates that `slot` is final: one aggregate, or two. -/
def footer (slot : UInt64) (block : ByteArray) (signatures bitmaps : Array ByteArray) : Alpenglow.Certs := Id.run do
  let mut b := Wire.putU64 (ByteArray.empty.push 1) slot ++ block
  for k in [0:signatures.size] do
    if k == 1 then
      b := b.push 1
    b := Wire.putU16 (b ++ signatures[k]!) bitmaps[k]!.size.toUInt64 ++ bitmaps[k]!
  if signatures.size == 1 then
    b := b.push 0
  return Alpenglow.parse ((b.push 0).push 0)

def version : UInt64 := 50093

def blockOf (slot : UInt64) : ByteArray := Sha256.hash (Wire.putU64 ByteArray.empty slot)

def fastCert (slot : UInt64) : Alpenglow.Certs :=
  let ranks := drawn slot 900
  footer slot (blockOf slot) #[signed (Alpenglow.vote 1 slot (blockOf slot) version) ranks] #[bitmapOf ranks count]

def slowCert (slot : UInt64) : Alpenglow.Certs :=
  let final := drawn (slot + 1000000) 800
  let forIt := drawn (slot + 2000000) 750
  footer slot (blockOf slot) #[signed (Alpenglow.vote 2 slot ByteArray.empty version) final, signed (Alpenglow.vote 1 slot (blockOf slot) version) forIt]
    #[bitmapOf final count, bitmapOf forIt count]

def voters : Array Snapshot.Voter := Id.run do
  let mut out : Array Snapshot.Voter := Array.emptyWithCapacity count
  for k in [0:count] do
    let key := generator.scale #[secretOf k]
    let id := Sha256.hash (Wire.putU64 (ByteArray.empty.push 1) k.toUInt64)
    let vote := Sha256.hash (Wire.putU64 (ByteArray.empty.push 2) k.toUInt64)
    out := out.push ⟨vote, id, stakeOf k, key.toBytes false, ByteArray.empty, 0⟩
  return out

def median (xs : Array UInt64) : UInt64 := Id.run do
  let mut s := xs
  -- insertion sort
  for i in [1:s.size] do
    let mut j := i
    while j > 0 && s[j - 1]! > s[j]! do
      let a := s[j - 1]!
      s := (s.set! (j - 1) s[j]!).set! j a
      j := j - 1
  return if s.size == 0 then 0 else s[s.size / 2]!

def best (xs : Array UInt64) : UInt64 := Id.run do
  let mut m : UInt64 := 0xFFFFFFFFFFFFFFFF
  for x in xs do
    if x < m then
      m := x
  return m

/-- The check: every verdict, printed, and their digest. -/
def check (s : Alpenglow.Signers) : IO Unit := do
  let mut log := ByteArray.empty
  let slot : UInt64 := 477663900
  let block := blockOf slot
  let forBlock := Alpenglow.vote 1 slot block version
  let forSlot := Alpenglow.vote 2 slot ByteArray.empty version
  let most := drawn 1 900
  let some_ := drawn 2 300
  let top : Array Nat := Id.run do
    let mut t : Array Nat := Array.emptyWithCapacity 400
    for k in [0:400] do
      t := t.push k
    return t
  let good := signed forBlock most
  let lines : Array (String × String) := #[
    ("fast, good", toString (Alpenglow.finalProven (footer slot block #[good] #[bitmapOf most count]) s version)),
    ("fast, another shred version", toString (Alpenglow.finalProven (footer slot block #[good] #[bitmapOf most count]) s (version + 1))),
    ("fast, signature of another block", toString (Alpenglow.finalProven (footer slot block #[signed (Alpenglow.vote 1 slot (blockOf (slot + 1)) version) most] #[bitmapOf most count]) s version)),
    ("fast, signature of the other vote", toString (Alpenglow.finalProven (footer slot block #[signed forSlot most] #[bitmapOf most count]) s version)),
    ("fast, too little stake (top 400)", toString (Alpenglow.finalProven (footer slot block #[signed forBlock top] #[bitmapOf top count]) s version)),
    ("slow, good", toString (Alpenglow.finalProven (footer slot block #[signed forSlot (drawn 3 800), signed forBlock (drawn 4 750)] #[bitmapOf (drawn 3 800) count, bitmapOf (drawn 4 750) count]) s version)),
    ("slow, aggregates swapped", toString (Alpenglow.finalProven (footer slot block #[signed forBlock (drawn 4 750), signed forSlot (drawn 3 800)] #[bitmapOf (drawn 3 800) count, bitmapOf (drawn 4 750) count]) s version)),
    ("slow, second bitmap of the first", toString (Alpenglow.finalProven (footer slot block #[signed forSlot (drawn 3 800), signed forBlock (drawn 4 750)] #[bitmapOf (drawn 3 800) count, bitmapOf (drawn 3 800) count]) s version)),
    ("slow, too little for the block (3 in 10)", toString (Alpenglow.finalProven (footer slot block #[signed forSlot (drawn 3 800), signed forBlock some_] #[bitmapOf (drawn 3 800) count, bitmapOf some_ count]) s version)),
    ("stake, most sign", toString (Alpenglow.signedStake s (bitmapOf most count) good forBlock)),
    ("stake, 3 in 10 sign", toString (Alpenglow.signedStake s (bitmapOf some_ count) (signed forBlock some_) forBlock)),
    ("stake, top 400 sign", toString (Alpenglow.signedStake s (bitmapOf top count) (signed forBlock top) forBlock)),
    ("stake, all sign", toString (Alpenglow.signedStake s (bitmapOf (drawn 5 1000) count) (signed forBlock (drawn 5 1000)) forBlock)),
    ("stake, one signs", toString (Alpenglow.signedStake s (bitmapOf #[17] count) (signed forBlock #[17]) forBlock)),
    ("stake, bitmap names one more", toString (Alpenglow.signedStake s (bitmapOf (most.push (outside most)) count) good forBlock)),
    ("stake, bitmap names one fewer", toString (Alpenglow.signedStake s (bitmapOf most.pop count) good forBlock)),
    ("stake, bitmap of 3 in 10 names one more", toString (Alpenglow.signedStake s (bitmapOf (some_.push (outside some_)) count) (signed forBlock some_) forBlock)),
    ("stake, a byte of the signature changed", toString (Alpenglow.signedStake s (bitmapOf most count) (good.set! 95 (good[95]! ^^^ 1)) forBlock)),
    ("stake, the signature's sign flag flipped", toString (Alpenglow.signedStake s (bitmapOf most count) (good.set! 0 (good[0]! ^^^ 0x20)) forBlock)),
    ("stake, a signature outside the group", toString (Alpenglow.signedStake s (bitmapOf most count) ((mapToCurve ⟨small 5, small 6⟩).toBytes true) forBlock)),
    ("stake, the point at infinity", toString (Alpenglow.signedStake s (bitmapOf most count) (Point.infinity.toBytes true) forBlock)),
    ("stake, nobody, the point at infinity", toString (Alpenglow.signedStake s (bitmapOf #[] count) (Point.infinity.toBytes true) forBlock)),
    ("stake, a rank nobody has", toString (Alpenglow.signedStake s (bitmapOf (most.push 1300) 1301) good forBlock)),
    ("stake, signature too short", toString (Alpenglow.signedStake s (bitmapOf most count) (good.extract 0 95) forBlock)),
    ("stake, the uncompressed flag", toString (Alpenglow.signedStake s (bitmapOf most count) (good.set! 0 (good[0]! &&& 0x7f)) forBlock))]
  for l in lines do
    let what := l.1
    let verdict := l.2
    IO.println s!"{what}: {verdict}"
    log := log ++ (what ++ "=" ++ verdict ++ "\n").toUTF8
  IO.println s!"all keys added {Hex.encode (s.all.toBytes false)}, stake {s.total}"
  log := log ++ s.all.toBytes false
  IO.println s!"digest {Hex.encode (Sha256.hash log)}"

def timeCerts (certs : Array Alpenglow.Certs) (s : Alpenglow.Signers) (rounds : Nat) : IO (Array UInt64 × Nat) := do
  let mut times : Array UInt64 := Array.emptyWithCapacity rounds
  let mut held := 0
  for _ in [0:rounds] do
    let t0 ← Sys.nowUs
    for c in certs do
      if Alpenglow.finalProven c s version then
        held := held + 1
    let t1 ← Sys.nowUs
    times := times.push ((t1 - t0) / certs.size.toUInt64)
  return (times, held)

def main : IO Unit := do
  let rounds := if (← Sys.argc) > 1 then (← Sys.arg 1).toNat! else 20
  let what := if (← Sys.argc) > 2 then ← Sys.arg 2 else "all"
  let vs := voters
  let e0 ← Sys.nowUs
  let s := Alpenglow.signers 900 vs
  let e1 ← Sys.nowUs
  if s.keys.size != count then
    IO.println s!"expected {count} keys, got {s.keys.size}"
    return
  for k in [0:count] do
    if s.stakes[k]! != stakeOf k then
      IO.println s!"rank {k} is not validator {k}"
      return
  if what == "epoch" then
    let mut ts : Array UInt64 := Array.emptyWithCapacity rounds
    for r in [0:rounds] do
      let a ← Sys.nowUs
      let t := Alpenglow.signers (901 + r.toUInt64) vs
      let b ← Sys.nowUs
      ts := ts.push (b - a + (if t.keys.size == 0 then 1 else 0))
    IO.println s!"epoch_signers_us best={best ts} median={median ts} (first {e1 - e0})"
    return
  if what == "field" then
    -- the arithmetic underneath, each N = 100,000 times in a chain
    let x0 := small 123456789
    let y := enter #v[0x1234567890abcdef, 0xfedcba0987654321, 0x0f0f0f0f0f0f0f0f, 0x1111111111111111, 0x2222222222222222, 0x0aaaaaaaaaaaaaaa]
    let n := 100000
    let t0 ← Sys.nowUs
    let mut x := x0
    for _ in [0:n] do
      x := fmul x y
    let t1 ← Sys.nowUs
    let mut a := x0
    for _ in [0:n] do
      a := fadd a y
    let t2 ← Sys.nowUs
    let mut b := x0
    for _ in [0:n] do
      b := fsub b y
    let t3 ← Sys.nowUs
    let mut c : Fp2 := ⟨x0, y⟩
    for _ in [0:n] do
      c := c.mul ⟨y, x0⟩
    let t4 ← Sys.nowUs
    let mut d : Fp12 := #v[c, ⟨x, y⟩, ⟨a, b⟩, c, ⟨y, y⟩, ⟨x0, x⟩]
    for _ in [0:n / 100] do
      d := mul12 d d
    let t5 ← Sys.nowUs
    IO.println s!"field_ns fmul={(t1 - t0) * 1000 / n.toUInt64} fadd={(t2 - t1) * 1000 / n.toUInt64} fsub={(t3 - t2) * 1000 / n.toUInt64} fp2mul={(t4 - t3) * 1000 / n.toUInt64} mul12={(t5 - t4) * 100000 / n.toUInt64} ({Hex.encode (bytesOf x ++ bytesOf a ++ bytesOf b ++ bytesOf c.a ++ bytesOf (d[1]'(by omega)).b)})"
    return
  if what == "all" || what == "check" then
    check s
    if what == "check" then
      return
  if what == "parts" then
    let slot : UInt64 := 477663900
    let ranks := drawn slot 900
    let bitmap := bitmapOf ranks count
    let message := Alpenglow.vote 1 slot (blockOf slot) version
    let signature := signed message ranks
    let mut tAdd : Array UInt64 := Array.emptyWithCapacity rounds
    let mut tSig : Array UInt64 := Array.emptyWithCapacity rounds
    let mut tHash : Array UInt64 := Array.emptyWithCapacity rounds
    let mut tAff : Array UInt64 := Array.emptyWithCapacity rounds
    let mut tMiller : Array UInt64 := Array.emptyWithCapacity rounds
    let mut tFinal : Array UInt64 := Array.emptyWithCapacity rounds
    let mut tAll : Array UInt64 := Array.emptyWithCapacity rounds
    let mut ok := 0
    for r in [0:rounds] do
      let t0 ← Sys.nowUs
      -- the keys, as signedStake adds them
      let mut n : UInt64 := 0
      for k in [0:count] do
        if Alpenglow.named bitmap k then
          n := n + 1
      let most := 2 * n > count.toUInt64
      let mut sum := G1.infinity
      for k in [0:count] do
        if Alpenglow.named bitmap k != most then
          sum := sum.add (G1.ofPoint s.keys[k]!)
      if most then
        sum := (G1.ofPoint s.all).add sum.neg
      let key := sum.toPoint
      let t1 ← Sys.nowUs
      let sig := match Point.ofBytes (if r == 1000000 then ByteArray.empty else signature) with
        | some p => p
        | none => Point.infinity
      let t2 ← Sys.nowUs
      let h := hashToCurve (if r == 1000000 then ByteArray.empty else message) Alpenglow.voteDomain
      let t3 ← Sys.nowUs
      let ps := Point.affineAll #[key, generator.neg]
      let qs := Point.affineAll #[h, sig]
      let t4 ← Sys.nowUs
      let f := miller ps qs
      let t5 ← Sys.nowUs
      let one := isOne12 (finalPower f)
      let t6 ← Sys.nowUs
      let whole := Alpenglow.signedStake s bitmap signature message
      let t7 ← Sys.nowUs
      if one && whole != 0 then
        ok := ok + 1
      tAdd := tAdd.push (t1 - t0)
      tSig := tSig.push (t2 - t1)
      tHash := tHash.push (t3 - t2)
      tAff := tAff.push (t4 - t3)
      tMiller := tMiller.push (t5 - t4)
      tFinal := tFinal.push (t6 - t5)
      tAll := tAll.push (t7 - t6)
    IO.println s!"parts_us (median of {rounds}): keys {median tAdd} signature {median tSig} hash {median tHash} affine {median tAff} miller {median tMiller} final {median tFinal}; signedStake whole {median tAll}; held {ok}"
    return
  let mut fast : Array Alpenglow.Certs := Array.emptyWithCapacity 8
  let mut slow : Array Alpenglow.Certs := Array.emptyWithCapacity 8
  for i in [0:8] do
    fast := fast.push (fastCert (477663000 + i.toUInt64))
    slow := slow.push (slowCert (477664000 + i.toUInt64))
  if what == "all" || what == "fast" then
    let r ← timeCerts fast s rounds
    IO.println s!"fast_cert_us best={best r.1} median={median r.1} held={r.2}/{rounds * 8}"
  if what == "all" || what == "slow" then
    let r ← timeCerts slow s rounds
    IO.println s!"slow_cert_us best={best r.1} median={median r.1} held={r.2}/{rounds * 8}"
