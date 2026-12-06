import Crypto.Ed25519

/-! The machine code `leanc` puts in the place of Ed25519's point operations, `Proj.Machine.dbl`,
`Completed.Machine.toProj` and `.toPoint`, and `Point.Machine.addCached` and `.subCached`
(leanc/code/ed25519_points.py), against the Lean they stand for (`Proj.Ref.dbl` and the others, on top of
`Fe`'s operations), and against the same formulas as they were written before they were moved into `Ref`
(copied below, as they were), on top of `Fe.Ref`'s operations: plain Lean all the way down. Points are compared
coordinate by coordinate and limb for limb, not as points or modulo p: the three must give the same words. On
points whose coordinates are the numbers at the edges (0, 1, p − 1, p, 2p, 2²⁵⁵ − 1, single bits and their
complements, and limbs at and past the bounds the arithmetic keeps them under, up to 2⁶⁴ − 1, where the Lean
lets words wrap around), every point with every other as the one added; on 20000 random points in each range a
limb can be in (reduced, under the bound the arithmetic keeps, under 2⁶², any 64 bits), each also as operands that
nothing else holds, whose field elements become the result's, and partly so; and on a chain of 100000
doublings and additions fed back into itself, as a signature check does. Native only: under the official
toolchain `Machine`'s and `Ref`'s are one definition. -/

open Ed25519

namespace Old

def toProj (c : Completed) : Proj := ⟨Fe.Ref.mul c.e c.f, Fe.Ref.mul c.g c.h, Fe.Ref.mul c.f c.g⟩

def toPoint (c : Completed) : Point :=
  ⟨Fe.Ref.mul c.e c.f, Fe.Ref.mul c.g c.h, Fe.Ref.mul c.f c.g, Fe.Ref.mul c.e c.h⟩

def dbl (p : Proj) : Completed :=
  let a := Fe.Ref.sq p.x
  let b := Fe.Ref.sq p.y
  let zz := Fe.Ref.sq p.z
  let c := Fe.Ref.add zz zz
  let h := Fe.Ref.add a b
  let xy := Fe.Ref.add p.x p.y
  let e := Fe.Ref.sub h (Fe.Ref.sq xy)
  let g := Fe.Ref.sub a b
  let f := Fe.Ref.add c g
  ⟨e, f, g, h⟩

def addCached (p : Point) (q : Cached) : Completed :=
  let a := Fe.Ref.mul (Fe.Ref.sub p.y p.x) q.yMinusX
  let b := Fe.Ref.mul (Fe.Ref.add p.y p.x) q.yPlusX
  let c := Fe.Ref.mul p.t q.t2d
  let dd := Fe.Ref.mul p.z q.z2
  ⟨Fe.Ref.sub b a, Fe.Ref.sub dd c, Fe.Ref.add dd c, Fe.Ref.add b a⟩

def subCached (p : Point) (q : Cached) : Completed :=
  let a := Fe.Ref.mul (Fe.Ref.sub p.y p.x) q.yPlusX
  let b := Fe.Ref.mul (Fe.Ref.add p.y p.x) q.yMinusX
  let c := Fe.Ref.mul p.t q.t2d
  let dd := Fe.Ref.mul p.z q.z2
  ⟨Fe.Ref.sub b a, Fe.Ref.add dd c, Fe.Ref.sub dd c, Fe.Ref.add b a⟩

end Old

def same (a b : Fe) : Bool := a.l0 == b.l0 && a.l1 == b.l1 && a.l2 == b.l2 && a.l3 == b.l3 && a.l4 == b.l4

def sameC (a b : Completed) : Bool := same a.e b.e && same a.f b.f && same a.g b.g && same a.h b.h

def sameJ (a b : Proj) : Bool := same a.x b.x && same a.y b.y && same a.z b.z

def sameP (a b : Point) : Bool := same a.x b.x && same a.y b.y && same a.z b.z && same a.t b.t

/-- How many of the five operations on these four numbers are the same three ways: the public ones (the machine
code, with BMI2), `Ref`'s and `Old`'s. -/
def against (w0 w1 w2 w3 v0 v1 v2 v3 : Fe) : Nat :=
  let c : Completed := ⟨w0, w1, w2, w3⟩
  let j : Proj := ⟨w0, w1, w2⟩
  let p : Point := ⟨w0, w1, w2, w3⟩
  let q : Cached := ⟨v0, v1, v2, v3⟩
  (if sameC j.dbl (Old.dbl j) && sameC (Proj.Ref.dbl j) (Old.dbl j) then 1 else 0)
    + (if sameJ c.toProj (Old.toProj c) && sameJ (Completed.Ref.toProj c) (Old.toProj c) then 1 else 0)
    + (if sameP c.toPoint (Old.toPoint c) && sameP (Completed.Ref.toPoint c) (Old.toPoint c) then 1 else 0)
    + (if sameC (p.addCached q) (Old.addCached p q) && sameC (Point.Ref.addCached p q) (Old.addCached p q) then 1
       else 0)
    + (if sameC (p.subCached q) (Old.subCached p q) && sameC (Point.Ref.subCached p q) (Old.subCached p q) then 1
       else 0)

/-- A copy of `a`, in a field element nothing else holds. -/
def fresh (a : Fe) : Fe := ⟨a.l0, a.l1, a.l2, a.l3, a.l4⟩

/-- The same five operations on operands that nothing else holds, whose field elements the machine code makes
the result's: all of them new (`shared` 0), all but the first new (1), or new but the operand itself held twice
(2, from an array). -/
def againstOwned (w0 w1 w2 w3 v0 v1 v2 v3 : Fe) (shared : Nat) : Nat := Id.run do
  let q : Cached := ⟨v0, v1, v2, v3⟩
  let c : Completed := ⟨w0, w1, w2, w3⟩
  let j : Proj := ⟨w0, w1, w2⟩
  let p : Point := ⟨w0, w1, w2, w3⟩
  let first := if shared == 1 then w0 else fresh w0
  let mut n := 0
  if shared == 2 then
    let cs := #[(⟨fresh w0, fresh w1, fresh w2, fresh w3⟩ : Completed)]
    let js := #[(⟨fresh w0, fresh w1, fresh w2⟩ : Proj)]
    let ps := #[(⟨fresh w0, fresh w1, fresh w2, fresh w3⟩ : Point)]
    let c1 := if h : 0 < cs.size then cs[0] else c
    let j1 := if h : 0 < js.size then js[0] else j
    let p1 := if h : 0 < ps.size then ps[0] else p
    if sameC j1.dbl (Old.dbl j) then n := n + 1
    if sameJ c1.toProj (Old.toProj c) then n := n + 1
    if sameP c1.toPoint (Old.toPoint c) then n := n + 1
    if sameC (p1.addCached q) (Old.addCached p q) then n := n + 1
    if sameC (p1.subCached q) (Old.subCached p q) then n := n + 1
    -- (the arrays still hold the operands after the operations)
    n := n + cs.size + js.size + ps.size - 3
  else
    if sameC (Proj.dbl ⟨first, fresh w1, fresh w2⟩) (Old.dbl j) then n := n + 1
    if sameJ (Completed.toProj ⟨first, fresh w1, fresh w2, fresh w3⟩) (Old.toProj c) then n := n + 1
    if sameP (Completed.toPoint ⟨first, fresh w1, fresh w2, fresh w3⟩) (Old.toPoint c) then n := n + 1
    if sameC (Point.addCached ⟨first, fresh w1, fresh w2, fresh w3⟩ q) (Old.addCached p q) then n := n + 1
    if sameC (Point.subCached ⟨first, fresh w1, fresh w2, fresh w3⟩ q) (Old.subCached p q) then n := n + 1
  return n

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

/-- `n` random sets of eight numbers of a `kind`, on operands also held elsewhere and on operands held by nothing
else (`againstOwned`, three ways): how many results agree, and the next state. -/
def randomPoints (s0 : UInt64) (kind n : Nat) : UInt64 × Nat := Id.run do
  let mut s := s0
  let mut agree := 0
  for _ in [0:n] do
    let r0 := limbs s kind
    let r1 := limbs r0.1 kind
    let r2 := limbs r1.1 kind
    let r3 := limbs r2.1 kind
    let r4 := limbs r3.1 kind
    let r5 := limbs r4.1 kind
    let r6 := limbs r5.1 kind
    let r7 := limbs r6.1 kind
    s := r7.1
    agree := agree + against r0.2 r1.2 r2.2 r3.2 r4.2 r5.2 r6.2 r7.2
    for shared in [0:3] do
      agree := agree + againstOwned r0.2 r1.2 r2.2 r3.2 r4.2 r5.2 r6.2 r7.2 shared
  return (s, agree)

def main : IO Unit := do
  IO.println s!"the processor has BMI2: {Fast.bmi2}"
  let es := edges
  let n := es.size
  let mut agree := 0
  let mut total := 0
  for i in [0:n] do
    for k in [0:n] do
      if k % 8 == i % 8 then
        agree := agree + against es[i]! es[(i + 1) % n]! es[(i + 2) % n]! es[(i + 3) % n]! es[k]! es[(k + 5) % n]!
          es[(k + 7) % n]! es[(k + 11) % n]!
        total := total + 5
  IO.println s!"edges ({n} numbers), points of four in a row, with one in eight of the others: {agree} of {total} the same"
  let mut s : UInt64 := 25519
  for kind in [0:4] do
    let r := randomPoints s kind 20000
    s := r.1
    IO.println s!"random limbs {kindName kind}, 20000 points, five operations four ways: {r.2} of 400000 the same"
  -- a chain fed back into itself, as `doubleScalarMulVartime` runs: double, add or take away, back to `Proj`
  let base : Point := ⟨⟨9, 0, 0, 0, 0⟩, ⟨m51 - 20, m51, m51, m51, m51⟩, ⟨1, 0, 0, 0, 0⟩, ⟨1234567, 89, 0, 5, 1⟩⟩
  let q := base.toCached
  let mut r : Proj := ⟨base.x, base.y, base.z⟩
  let mut rr := r
  let mut ro := r
  for i in [0:100000] do
    let c := r.dbl
    let c := if i % 3 == 0 then c.toPoint.addCached q else if i % 3 == 1 then c.toPoint.subCached q else c
    r := c.toProj
    let c := Proj.Ref.dbl rr
    let c := if i % 3 == 0 then Point.Ref.addCached (Completed.Ref.toPoint c) q
      else if i % 3 == 1 then Point.Ref.subCached (Completed.Ref.toPoint c) q else c
    rr := Completed.Ref.toProj c
    let c := Old.dbl ro
    let c := if i % 3 == 0 then Old.addCached (Old.toPoint c) q
      else if i % 3 == 1 then Old.subCached (Old.toPoint c) q else c
    ro := Old.toProj c
  let ok := sameJ r ro && sameJ rr ro
  IO.println s!"a chain of 100000 doublings, additions and subtractions: {if ok then "the same" else "not the same"}"
  IO.println s!"where it ends: {Hex.encode (Fe.toBytes r.x)}"
