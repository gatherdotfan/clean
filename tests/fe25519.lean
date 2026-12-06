import Crypto.Ed25519

/-! The machine code `leanc` puts in the place of `Ed25519.Fe.Machine.mul`, `.sq`, `.add` and `.sub`
(leanc/code/fe25519.py) against the Lean it stands for (`Ed25519.Fe.Ref`), and against the field arithmetic as it
was written before it was moved into `Ref` (copied below, as it was, but for the four names of `sq` that it never
used, which have a `_` in front, as in `Ref.sq`). Field elements are compared limb for limb, not modulo p: the three
must give the same five words. On the numbers at the edges (0, 1, p − 1, p, 2p, 2²⁵⁵ − 1, single bits and their
complements, and limbs at and past the bounds the arithmetic keeps them under, up to 2⁶⁴ − 1, where the Lean lets
words wrap around), on every pair of them, on 20000 random pairs in each range a limb can be in (reduced, under the
bound the arithmetic keeps, under 2⁶², any 64 bits), on numbers that are p, 2p or 2²⁵⁵ more than they need to be,
and on a chain of 100000 steps fed back into itself before it is reduced. Native only: under the official toolchain
`Machine`'s and `Ref`'s are one definition. -/

open Ed25519

namespace Old

def mask51 : UInt64 := 0x7ffffffffffff

/-- Propagates carries and folds the overflow above 2^255 back in (times 19).
Accepts limbs up to about 2^62 and restores the limb invariant. -/
def carry (r0 r1 r2 r3 r4 : UInt64) : Fe :=
  let r1 := r1 + (r0 >>> 51)
  let r2 := r2 + (r1 >>> 51)
  let r3 := r3 + (r2 >>> 51)
  let r4 := r4 + (r3 >>> 51)
  let top := r4 >>> 51
  let t0 := (r0 &&& mask51) + 19 * top
  let t1 := (r1 &&& mask51) + (t0 >>> 51)
  ⟨t0 &&& mask51, t1, r2 &&& mask51, r3 &&& mask51, r4 &&& mask51⟩

def add (a b : Fe) : Fe :=
  carry (a.l0 + b.l0) (a.l1 + b.l1) (a.l2 + b.l2) (a.l3 + b.l3) (a.l4 + b.l4)

/-- `a - b`. Adds 2p first, whose limbs (2^52 - 38 and 2^52 - 2) all exceed the bound on b's, so no
limb can underflow. -/
def sub (a b : Fe) : Fe :=
  carry (a.l0 + 0xfffffffffffda - b.l0) (a.l1 + 0xffffffffffffe - b.l1) (a.l2 + 0xffffffffffffe - b.l2)
    (a.l3 + 0xffffffffffffe - b.l3) (a.l4 + 0xffffffffffffe - b.l4)


/-- Schoolbook 5x5 multiplication, the products that pass 2^255 taken times 19 at once (b's limbs times
19 stay below 2^56). Column k collects the five products of weight 2^(51k) in 128 bits, `lo` and `hi`:
each product is below 2^107, so a column is below 2^110. -/
def mul (a b : Fe) : Fe :=
  let a0 := a.l0
  let a1 := a.l1
  let a2 := a.l2
  let a3 := a.l3
  let a4 := a.l4
  let b0 := b.l0
  let b1 := b.l1
  let b2 := b.l2
  let b3 := b.l3
  let b4 := b.l4
  let b1t := b1 * 19
  let b2t := b2 * 19
  let b3t := b3 * 19
  let b4t := b4 * 19
  -- column 0
  let lo := a0 * b0
  let hi := Fast.mulHi a0 b0
  let p := a1 * b4t
  let lo := lo + p
  let hi := hi + Fast.mulHi a1 b4t + Fast.bit (lo < p)
  let p := a2 * b3t
  let lo := lo + p
  let hi := hi + Fast.mulHi a2 b3t + Fast.bit (lo < p)
  let p := a3 * b2t
  let lo := lo + p
  let hi := hi + Fast.mulHi a3 b2t + Fast.bit (lo < p)
  let p := a4 * b1t
  let lo := lo + p
  let hi := hi + Fast.mulHi a4 b1t + Fast.bit (lo < p)
  let lo0 := lo
  let hi0 := hi
  -- column 1
  let lo := a0 * b1
  let hi := Fast.mulHi a0 b1
  let p := a1 * b0
  let lo := lo + p
  let hi := hi + Fast.mulHi a1 b0 + Fast.bit (lo < p)
  let p := a2 * b4t
  let lo := lo + p
  let hi := hi + Fast.mulHi a2 b4t + Fast.bit (lo < p)
  let p := a3 * b3t
  let lo := lo + p
  let hi := hi + Fast.mulHi a3 b3t + Fast.bit (lo < p)
  let p := a4 * b2t
  let lo := lo + p
  let hi := hi + Fast.mulHi a4 b2t + Fast.bit (lo < p)
  let lo1 := lo
  let hi1 := hi
  -- column 2
  let lo := a0 * b2
  let hi := Fast.mulHi a0 b2
  let p := a1 * b1
  let lo := lo + p
  let hi := hi + Fast.mulHi a1 b1 + Fast.bit (lo < p)
  let p := a2 * b0
  let lo := lo + p
  let hi := hi + Fast.mulHi a2 b0 + Fast.bit (lo < p)
  let p := a3 * b4t
  let lo := lo + p
  let hi := hi + Fast.mulHi a3 b4t + Fast.bit (lo < p)
  let p := a4 * b3t
  let lo := lo + p
  let hi := hi + Fast.mulHi a4 b3t + Fast.bit (lo < p)
  let lo2 := lo
  let hi2 := hi
  -- column 3
  let lo := a0 * b3
  let hi := Fast.mulHi a0 b3
  let p := a1 * b2
  let lo := lo + p
  let hi := hi + Fast.mulHi a1 b2 + Fast.bit (lo < p)
  let p := a2 * b1
  let lo := lo + p
  let hi := hi + Fast.mulHi a2 b1 + Fast.bit (lo < p)
  let p := a3 * b0
  let lo := lo + p
  let hi := hi + Fast.mulHi a3 b0 + Fast.bit (lo < p)
  let p := a4 * b4t
  let lo := lo + p
  let hi := hi + Fast.mulHi a4 b4t + Fast.bit (lo < p)
  let lo3 := lo
  let hi3 := hi
  -- column 4
  let lo := a0 * b4
  let hi := Fast.mulHi a0 b4
  let p := a1 * b3
  let lo := lo + p
  let hi := hi + Fast.mulHi a1 b3 + Fast.bit (lo < p)
  let p := a2 * b2
  let lo := lo + p
  let hi := hi + Fast.mulHi a2 b2 + Fast.bit (lo < p)
  let p := a3 * b1
  let lo := lo + p
  let hi := hi + Fast.mulHi a3 b1 + Fast.bit (lo < p)
  let p := a4 * b0
  let lo := lo + p
  let hi := hi + Fast.mulHi a4 b0 + Fast.bit (lo < p)
  let lo4 := lo
  let hi4 := hi
  -- carry each column into the next: a column's sum is below 2^109, so what it passes on is below 2^58
  let r0 := lo0 &&& mask51
  let c := (lo0 >>> 51) ||| (hi0 <<< 13)
  let lo1 := lo1 + c
  let hi1 := hi1 + Fast.bit (lo1 < c)
  let r1 := lo1 &&& mask51
  let c := (lo1 >>> 51) ||| (hi1 <<< 13)
  let lo2 := lo2 + c
  let hi2 := hi2 + Fast.bit (lo2 < c)
  let r2 := lo2 &&& mask51
  let c := (lo2 >>> 51) ||| (hi2 <<< 13)
  let lo3 := lo3 + c
  let hi3 := hi3 + Fast.bit (lo3 < c)
  let r3 := lo3 &&& mask51
  let c := (lo3 >>> 51) ||| (hi3 <<< 13)
  let lo4 := lo4 + c
  let hi4 := hi4 + Fast.bit (lo4 < c)
  let r4 := lo4 &&& mask51
  -- and what passes the top, times 19
  let c := (lo4 >>> 51) ||| (hi4 <<< 13)
  let r0 := r0 + 19 * c
  ⟨r0 &&& mask51, r1 + (r0 >>> 51), r2, r3, r4⟩

/-- Squaring: the same columns, with the symmetric products counted once and doubled. -/
def sq (a : Fe) : Fe :=
  let a0 := a.l0
  let a1 := a.l1
  let a2 := a.l2
  let a3 := a.l3
  let a4 := a.l4
  let d1 := a1 * 2
  let d2 := a2 * 2
  let d3 := a3 * 2
  let d4 := a4 * 2
  let _a1t := a1 * 19
  let _a2t := a2 * 19
  let a3t := a3 * 19
  let a4t := a4 * 19
  let _d1t := a1 * 38
  let _d2t := a2 * 38
  let d3t := a3 * 38
  let d4t := a4 * 38
  -- column 0
  let lo := a0 * a0
  let hi := Fast.mulHi a0 a0
  let p := a1 * d4t
  let lo := lo + p
  let hi := hi + Fast.mulHi a1 d4t + Fast.bit (lo < p)
  let p := a2 * d3t
  let lo := lo + p
  let hi := hi + Fast.mulHi a2 d3t + Fast.bit (lo < p)
  let lo0 := lo
  let hi0 := hi
  -- column 1
  let lo := a0 * d1
  let hi := Fast.mulHi a0 d1
  let p := a2 * d4t
  let lo := lo + p
  let hi := hi + Fast.mulHi a2 d4t + Fast.bit (lo < p)
  let p := a3 * a3t
  let lo := lo + p
  let hi := hi + Fast.mulHi a3 a3t + Fast.bit (lo < p)
  let lo1 := lo
  let hi1 := hi
  -- column 2
  let lo := a0 * d2
  let hi := Fast.mulHi a0 d2
  let p := a1 * a1
  let lo := lo + p
  let hi := hi + Fast.mulHi a1 a1 + Fast.bit (lo < p)
  let p := a3 * d4t
  let lo := lo + p
  let hi := hi + Fast.mulHi a3 d4t + Fast.bit (lo < p)
  let lo2 := lo
  let hi2 := hi
  -- column 3
  let lo := a0 * d3
  let hi := Fast.mulHi a0 d3
  let p := a1 * d2
  let lo := lo + p
  let hi := hi + Fast.mulHi a1 d2 + Fast.bit (lo < p)
  let p := a4 * a4t
  let lo := lo + p
  let hi := hi + Fast.mulHi a4 a4t + Fast.bit (lo < p)
  let lo3 := lo
  let hi3 := hi
  -- column 4
  let lo := a0 * d4
  let hi := Fast.mulHi a0 d4
  let p := a1 * d3
  let lo := lo + p
  let hi := hi + Fast.mulHi a1 d3 + Fast.bit (lo < p)
  let p := a2 * a2
  let lo := lo + p
  let hi := hi + Fast.mulHi a2 a2 + Fast.bit (lo < p)
  let lo4 := lo
  let hi4 := hi
  -- carry each column into the next: a column's sum is below 2^109, so what it passes on is below 2^58
  let r0 := lo0 &&& mask51
  let c := (lo0 >>> 51) ||| (hi0 <<< 13)
  let lo1 := lo1 + c
  let hi1 := hi1 + Fast.bit (lo1 < c)
  let r1 := lo1 &&& mask51
  let c := (lo1 >>> 51) ||| (hi1 <<< 13)
  let lo2 := lo2 + c
  let hi2 := hi2 + Fast.bit (lo2 < c)
  let r2 := lo2 &&& mask51
  let c := (lo2 >>> 51) ||| (hi2 <<< 13)
  let lo3 := lo3 + c
  let hi3 := hi3 + Fast.bit (lo3 < c)
  let r3 := lo3 &&& mask51
  let c := (lo3 >>> 51) ||| (hi3 <<< 13)
  let lo4 := lo4 + c
  let hi4 := hi4 + Fast.bit (lo4 < c)
  let r4 := lo4 &&& mask51
  -- and what passes the top, times 19
  let c := (lo4 >>> 51) ||| (hi4 <<< 13)
  let r0 := r0 + 19 * c
  ⟨r0 &&& mask51, r1 + (r0 >>> 51), r2, r3, r4⟩

end Old

def same (a b : Fe) : Bool := a.l0 == b.l0 && a.l1 == b.l1 && a.l2 == b.l2 && a.l3 == b.l3 && a.l4 == b.l4

/-- How many of `a × b`, `a²`, `a + b` and `a − b` are the same three ways: `Fe`'s (the machine code, with
BMI2), `Fe.Ref`'s and `Old`'s. -/
def against (a b : Fe) : Nat :=
  (if same (Fe.mul a b) (Old.mul a b) && same (Fe.Ref.mul a b) (Old.mul a b) then 1 else 0)
    + (if same (Fe.sq a) (Old.sq a) && same (Fe.Ref.sq a) (Old.sq a) then 1 else 0)
    + (if same (Fe.add a b) (Old.add a b) && same (Fe.Ref.add a b) (Old.add a b) then 1 else 0)
    + (if same (Fe.sub a b) (Old.sub a b) && same (Fe.Ref.sub a b) (Old.sub a b) then 1 else 0)

def m51 : UInt64 := 0x7ffffffffffff

def all (x : UInt64) : Fe := ⟨x, x, x, x, x⟩

/-- Limb `i` is `x`, the others `rest`. -/
def oneLimb (i : Nat) (x rest : UInt64) : Fe :=
  ⟨if i == 0 then x else rest, if i == 1 then x else rest, if i == 2 then x else rest,
   if i == 3 then x else rest, if i == 4 then x else rest⟩

/-- Limbs at and past the bounds: 2⁵¹ − 1 (reduced), 2⁵¹, 2⁵¹ + 2¹³ − 1 (the most the arithmetic leaves),
2⁵² − 1, 2⁵⁶, 2⁶² − 1 (about the most `carry` takes), 2⁶³ and 2⁶⁴ − 1. -/
def limits : Array UInt64 :=
  #[0x7ffffffffffff, 0x8000000000000, 0x8000000001fff, 0xfffffffffffff, 0x100000000000000, 0x3fffffffffffffff,
    0x8000000000000000, 0xffffffffffffffff]

/-- 0, 1, 2, 19, p − 1, p, p + 1, 2p (as `sub` adds it), 2²⁵⁵ − 1, 2²⁵⁵ − 2, 2p − 1 (its top limb past 2⁵¹),
single bits and their complements, and the limits, in every limb and in one limb at a time. -/
def edges : Array Fe := Id.run do
  let mut out : Array Fe := #[⟨0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0⟩, ⟨19, 0, 0, 0, 0⟩,
    ⟨m51 - 19, m51, m51, m51, m51⟩, ⟨m51 - 18, m51, m51, m51, m51⟩, ⟨m51 - 17, m51, m51, m51, m51⟩,
    ⟨0xfffffffffffda, 0xffffffffffffe, 0xffffffffffffe, 0xffffffffffffe, 0xffffffffffffe⟩, all m51,
    ⟨m51 - 1, m51, m51, m51, m51⟩, ⟨m51 - 38, m51, m51, m51, m51 + 0x8000000000000⟩]
  for i in [0:255] do
    let b := oneLimb (i / 51) ((1 : UInt64) <<< (i % 51).toUInt64) 0
    out := out.push b
    out := out.push ⟨m51 ^^^ b.l0, m51 ^^^ b.l1, m51 ^^^ b.l2, m51 ^^^ b.l3, m51 ^^^ b.l4⟩
  for x in limits do
    out := out.push (all x)
    for i in [0:5] do
      out := out.push (oneLimb i x 0)
  return out

def splitmix (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (s, z ^^^ (z >>> 31))

/-- A random limb: under 2⁵¹ (`kind` 0), under 2⁵¹ + 2¹³ (1), under 2⁶² (2), or any 64 bits (3). -/
def limb (x : UInt64) (kind : Nat) : UInt64 :=
  if kind == 0 then x &&& m51
  else if kind == 1 then (x &&& 0xfffffffffffff) % 0x8000000002000
  else if kind == 2 then x &&& 0x3fffffffffffffff
  else x

/-- Five random limbs of a `kind`, and the next state. -/
def limbs (s : UInt64) (kind : Nat) : UInt64 × Fe :=
  let r0 := splitmix s
  let r1 := splitmix r0.1
  let r2 := splitmix r1.1
  let r3 := splitmix r2.1
  let r4 := splitmix r3.1
  (r4.1, ⟨limb r0.2 kind, limb r1.2 kind, limb r2.2 kind, limb r3.2 kind, limb r4.2 kind⟩)

def kindName (kind : Nat) : String :=
  if kind == 0 then "reduced" else if kind == 1 then "under 2^51 + 2^13" else if kind == 2 then "under 2^62"
  else "any 64 bits"

/-- `n` random pairs of a `kind`: how many results agree, and the next state. -/
def randomPairs (s0 : UInt64) (kind n : Nat) : UInt64 × Nat := Id.run do
  let mut s := s0
  let mut agree := 0
  for _ in [0:n] do
    let ra := limbs s kind
    let rb := limbs ra.1 kind
    s := rb.1
    agree := agree + against ra.2 rb.2
  return (s, agree)

/-- `a` plus p, 2p or 2²⁵⁵ limb by limb: the same number modulo p, not reduced. -/
def plusP (a : Fe) : Fe := ⟨a.l0 + m51 - 18, a.l1 + m51, a.l2 + m51, a.l3 + m51, a.l4 + m51⟩
def plus2P (a : Fe) : Fe :=
  ⟨a.l0 + 0xfffffffffffda, a.l1 + 0xffffffffffffe, a.l2 + 0xffffffffffffe, a.l3 + 0xffffffffffffe, a.l4 + 0xffffffffffffe⟩
def plusTop (a : Fe) : Fe := { a with l4 := a.l4 + 0x8000000000000 }

def main : IO Unit := do
  IO.println s!"the processor has BMI2: {Fast.bmi2}"
  let es := edges
  let mut agree := 0
  for a in es do
    for b in es do
      agree := agree + against a b
  IO.println s!"edges ({es.size} numbers), every pair, × ² + −: {agree} of {4 * es.size * es.size} the same three ways"
  let mut s : UInt64 := 25519
  for kind in [0:4] do
    let r := randomPairs s kind 20000
    s := r.1
    IO.println s!"random limbs {kindName kind}, 20000 pairs, × ² + −: {r.2} of 80000 the same three ways"
  -- not reduced: the same numbers plus p, 2p or 2^255, against each other and against themselves
  agree := 0
  for _ in [0:20000] do
    let ra := limbs s 0
    let rb := limbs ra.1 1
    s := rb.1
    let a := ra.2
    let b := rb.2
    agree := agree + against (plusP a) b + against (plus2P a) (plusTop b) + against (plusTop a) (plusP a)
  IO.println s!"not reduced (+ p, + 2p, + 2^255), 60000 pairs, × ² + −: {agree} of 240000 the same three ways"
  -- a chain fed back into itself before it is reduced, as a signature check does
  let mut x : Fe := ⟨9, 0, 0, 0, 0⟩
  let mut y : Fe := ⟨m51 - 20, m51, m51, m51, m51⟩
  let mut xo := x
  let mut yo := y
  let mut xr := x
  let mut yr := y
  for _ in [0:100000] do
    x := Fe.mul (Fe.add x y) (Fe.sq (Fe.sub y x))
    y := Fe.sub (Fe.sq y) (Fe.mul x y)
    xr := Fe.Ref.mul (Fe.Ref.add xr yr) (Fe.Ref.sq (Fe.Ref.sub yr xr))
    yr := Fe.Ref.sub (Fe.Ref.sq yr) (Fe.Ref.mul xr yr)
    xo := Old.mul (Old.add xo yo) (Old.sq (Old.sub yo xo))
    yo := Old.sub (Old.sq yo) (Old.mul xo yo)
  let ok := same x xo && same y yo && same xr xo && same yr yo
  IO.println s!"a chain of 100000 steps of × ² + −: {if ok then "the same" else "not the same"}, {Hex.encode (Fe.toBytes x)}"
