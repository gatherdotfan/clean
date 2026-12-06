import Crypto.Bls12381

/-! The machine code `leanc` puts in the place of `Fast.mulMont6`, `Fast.addMod6` and `Fast.subMod6`
(leanc/code/field6.py) against the Lean it stands for (`Fast.Ref`), and against BLS12-381's `fmul`, `fadd`
and `fsub` as they were written before they were moved into `Fast` (copied below, as they were). On the
numbers at the edges (0, 1, p − 1, p, p + 1, 2p − 1, 2³⁸¹ − 1, 2³⁸⁴ − 1, single bits and their complements),
on every pair of them, on random numbers below p and below 2³⁸⁴ (where the Lean lets the top word wrap), and
on other moduli with their −m⁻¹ and with a wrong one. Native only: under the official toolchain the three
are one definition. -/

open Bls12381

namespace Old

/-- The six words `r`, less p if they are at least p (`r` below 2p, where it is used). -/
@[inline] def reduceOnce (r0 r1 r2 r3 r4 r5 : UInt64) : Fp :=
  let w0 := Fast.bit (r0 < 0xb9feffffffffaaab)
  let e1 := r1 - 0x1eabfffeb153ffff
  let w1 := Fast.bit (r1 < 0x1eabfffeb153ffff) ||| Fast.bit (e1 < w0)
  let e2 := r2 - 0x6730d2a0f6b0f624
  let w2 := Fast.bit (r2 < 0x6730d2a0f6b0f624) ||| Fast.bit (e2 < w1)
  let e3 := r3 - 0x64774b84f38512bf
  let w3 := Fast.bit (r3 < 0x64774b84f38512bf) ||| Fast.bit (e3 < w2)
  let e4 := r4 - 0x4b1ba7b6434bacd7
  let w4 := Fast.bit (r4 < 0x4b1ba7b6434bacd7) ||| Fast.bit (e4 < w3)
  let e5 := r5 - 0x1a0111ea397fe69a
  let w5 := Fast.bit (r5 < 0x1a0111ea397fe69a) ||| Fast.bit (e5 < w4)
  -- (no borrow out of the top word: `r` is at least p)
  if w5 == 0 then #v[r0 - 0xb9feffffffffaaab, e1 - w0, e2 - w1, e3 - w2, e4 - w3, e5 - w4]
  else #v[r0, r1, r2, r3, r4, r5]

def fadd (a b : Fp) : Fp :=
  -- (p has three bits to spare in its top word: the sum cannot overflow)
  let a0 := a[0]'(by omega)
  let a1 := a[1]'(by omega)
  let a2 := a[2]'(by omega)
  let a3 := a[3]'(by omega)
  let a4 := a[4]'(by omega)
  let a5 := a[5]'(by omega)
  let s0 := a0 + b[0]'(by omega)
  let c0 := Fast.bit (s0 < a0)
  let t1 := a1 + b[1]'(by omega)
  let s1 := t1 + c0
  let c1 := Fast.bit (t1 < a1) ||| Fast.bit (s1 < t1)
  let t2 := a2 + b[2]'(by omega)
  let s2 := t2 + c1
  let c2 := Fast.bit (t2 < a2) ||| Fast.bit (s2 < t2)
  let t3 := a3 + b[3]'(by omega)
  let s3 := t3 + c2
  let c3 := Fast.bit (t3 < a3) ||| Fast.bit (s3 < t3)
  let t4 := a4 + b[4]'(by omega)
  let s4 := t4 + c3
  let c4 := Fast.bit (t4 < a4) ||| Fast.bit (s4 < t4)
  reduceOnce s0 s1 s2 s3 s4 (a5 + b[5]'(by omega) + c4)

/-- `a − b`, plus p if that goes below zero. -/
def fsub (a b : Fp) : Fp :=
  let a0 := a[0]'(by omega)
  let a1 := a[1]'(by omega)
  let a2 := a[2]'(by omega)
  let a3 := a[3]'(by omega)
  let a4 := a[4]'(by omega)
  let a5 := a[5]'(by omega)
  let b0 := b[0]'(by omega)
  let b1 := b[1]'(by omega)
  let b2 := b[2]'(by omega)
  let b3 := b[3]'(by omega)
  let b4 := b[4]'(by omega)
  let b5 := b[5]'(by omega)
  let w0 := Fast.bit (a0 < b0)
  let e1 := a1 - b1
  let w1 := Fast.bit (a1 < b1) ||| Fast.bit (e1 < w0)
  let e2 := a2 - b2
  let w2 := Fast.bit (a2 < b2) ||| Fast.bit (e2 < w1)
  let e3 := a3 - b3
  let w3 := Fast.bit (a3 < b3) ||| Fast.bit (e3 < w2)
  let e4 := a4 - b4
  let w4 := Fast.bit (a4 < b4) ||| Fast.bit (e4 < w3)
  let e5 := a5 - b5
  let w5 := Fast.bit (a5 < b5) ||| Fast.bit (e5 < w4)
  let d0 := a0 - b0
  let d1 := e1 - w0
  let d2 := e2 - w1
  let d3 := e3 - w2
  let d4 := e4 - w3
  let d5 := e5 - w4
  if w5 == 0 then #v[d0, d1, d2, d3, d4, d5]
  else
    -- (a borrow out of the top word: p added back, the carry out of the top dropped)
    let s0 := d0 + 0xb9feffffffffaaab
    let c0 := Fast.bit (s0 < d0)
    let t1 := d1 + 0x1eabfffeb153ffff
    let s1 := t1 + c0
    let c1 := Fast.bit (t1 < d1) ||| Fast.bit (s1 < t1)
    let t2 := d2 + 0x6730d2a0f6b0f624
    let s2 := t2 + c1
    let c2 := Fast.bit (t2 < d2) ||| Fast.bit (s2 < t2)
    let t3 := d3 + 0x64774b84f38512bf
    let s3 := t3 + c2
    let c3 := Fast.bit (t3 < d3) ||| Fast.bit (s3 < t3)
    let t4 := d4 + 0x4b1ba7b6434bacd7
    let s4 := t4 + c3
    let c4 := Fast.bit (t4 < d4) ||| Fast.bit (s4 < t4)
    #v[s0, s1, s2, s3, s4, d5 + 0x1a0111ea397fe69a + c4]

/-- The Montgomery product: `x × y / 2³⁸⁴` modulo p. One round per word of `y`; a carry out of an
addition is seen by the sum being smaller than what was added. -/
def fmul (x y : Fp) : Fp := Id.run do
  let x0 := x[0]'(by omega)
  let x1 := x[1]'(by omega)
  let x2 := x[2]'(by omega)
  let x3 := x[3]'(by omega)
  let x4 := x[4]'(by omega)
  let x5 := x[5]'(by omega)
  let mut t0 : UInt64 := 0
  let mut t1 : UInt64 := 0
  let mut t2 : UInt64 := 0
  let mut t3 : UInt64 := 0
  let mut t4 : UInt64 := 0
  let mut t5 : UInt64 := 0
  for h : i in [0:6] do
    have : i < 6 := h.upper
    let b := y[i]
    -- add `x` times this word of `y`
    let l0 := x0 * b
    let s0 := t0 + l0
    let c0 := Fast.mulHi x0 b + Fast.bit (s0 < l0)
    let l1 := x1 * b
    let u1 := t1 + l1
    let s1 := u1 + c0
    let c1 := Fast.mulHi x1 b + Fast.bit (u1 < l1) + Fast.bit (s1 < c0)
    let l2 := x2 * b
    let u2 := t2 + l2
    let s2 := u2 + c1
    let c2 := Fast.mulHi x2 b + Fast.bit (u2 < l2) + Fast.bit (s2 < c1)
    let l3 := x3 * b
    let u3 := t3 + l3
    let s3 := u3 + c2
    let c3 := Fast.mulHi x3 b + Fast.bit (u3 < l3) + Fast.bit (s3 < c2)
    let l4 := x4 * b
    let u4 := t4 + l4
    let s4 := u4 + c3
    let c4 := Fast.mulHi x4 b + Fast.bit (u4 < l4) + Fast.bit (s4 < c3)
    let l5 := x5 * b
    let u5 := t5 + l5
    let s5 := u5 + c4
    let c5 := Fast.mulHi x5 b + Fast.bit (u5 < l5) + Fast.bit (s5 < c4)
    -- add the multiple of p that makes the lowest word zero, and drop that word
    let q := s0 * 0x89f3fffcfffcfffd
    let m0 := q * 0xb9feffffffffaaab
    let d0 := Fast.mulHi q 0xb9feffffffffaaab + Fast.bit (s0 + m0 < m0)
    let m1 := q * 0x1eabfffeb153ffff
    let v1 := s1 + m1
    let r1 := v1 + d0
    let d1 := Fast.mulHi q 0x1eabfffeb153ffff + Fast.bit (v1 < m1) + Fast.bit (r1 < d0)
    let m2 := q * 0x6730d2a0f6b0f624
    let v2 := s2 + m2
    let r2 := v2 + d1
    let d2 := Fast.mulHi q 0x6730d2a0f6b0f624 + Fast.bit (v2 < m2) + Fast.bit (r2 < d1)
    let m3 := q * 0x64774b84f38512bf
    let v3 := s3 + m3
    let r3 := v3 + d2
    let d3 := Fast.mulHi q 0x64774b84f38512bf + Fast.bit (v3 < m3) + Fast.bit (r3 < d2)
    let m4 := q * 0x4b1ba7b6434bacd7
    let v4 := s4 + m4
    let r4 := v4 + d3
    let d4 := Fast.mulHi q 0x4b1ba7b6434bacd7 + Fast.bit (v4 < m4) + Fast.bit (r4 < d3)
    let m5 := q * 0x1a0111ea397fe69a
    let v5 := s5 + m5
    let r5 := v5 + d4
    let d5 := Fast.mulHi q 0x1a0111ea397fe69a + Fast.bit (v5 < m5) + Fast.bit (r5 < d4)
    t0 := r1
    t1 := r2
    t2 := r3
    t3 := r4
    t4 := r5
    t5 := c5 + d5
  return reduceOnce t0 t1 t2 t3 t4 t5

end Old

def ones : UInt64 := 0xffffffffffffffff

/-- 2^i, or 2^381 − 1 − 2^i when `inverted`. -/
def bitOf (i : Nat) (inverted : Bool) : Fp := Id.run do
  let mut out : Fp := zero
  for h : k in [0:6] do
    have : k < 6 := h.upper
    let b : UInt64 := if k == i / 64 then (1 : UInt64) <<< (i % 64).toUInt64 else 0
    let all : UInt64 := if k == 5 then 0x1fffffffffffffff else ones
    out := out.set k (if inverted then all ^^^ b else b)
  return out

def edges : Array Fp := Id.run do
  let one1 : Fp := #v[1, 0, 0, 0, 0, 0]
  let two : Fp := #v[2, 0, 0, 0, 0, 0]
  let mut out : Array Fp := #[zero, one1, two, subRaw p two, subRaw p one1, p,
    #v[0xb9feffffffffaaac, 0x1eabfffeb153ffff, 0x6730d2a0f6b0f624, 0x64774b84f38512bf, 0x4b1ba7b6434bacd7, 0x1a0111ea397fe69a],
    #v[0x73fdffffffff5555, 0x3d57fffd62a7ffff, 0xce61a541ed61ec48, 0xc8ee9709e70a257e, 0x96374f6c869759ae, 0x340223d472ffcd34],
    #v[ones, ones, ones, ones, ones, 0x1fffffffffffffff], #v[ones, ones, ones, ones, ones, ones],
    #v[0, 0, 0, 0, 0, 0x2000000000000000], #v[0, 0, 0, 0, 0, 0x8000000000000000],
    #v[ones, ones, ones, ones, ones, 0x7fffffffffffffff], one, small 2, minus 1, minus 2]
  for i in [0:384] do
    if i % 37 == 0 || i % 64 == 63 || i % 64 == 0 then
      out := out.push (bitOf i false)
      out := out.push (bitOf i true)
  return out

/-- splitmix64: the next state, and a number from it. -/
def splitmix (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (s, z ^^^ (z >>> 31))

/-- Six random words from the state `s`, the top one masked by `top`; and the next state. -/
def words (s top : UInt64) : UInt64 × Fp := Id.run do
  let mut s := s
  let mut w : Array UInt64 := #[]
  for _ in [0:6] do
    let r := splitmix s
    s := r.1
    w := w.push r.2
  return (s, #v[w[0]!, w[1]!, w[2]!, w[3]!, w[4]!, w[5]! &&& top])

/-- −m⁻¹ modulo 2⁶⁴, for odd m (Newton's iteration). -/
def negInv (m0 : UInt64) : UInt64 := Id.run do
  let mut x : UInt64 := 1
  for _ in [0:6] do
    x := x * (2 - m0 * x)
  return 0 - x

def eq6 (a b : Fp) : Bool := Bls12381.same a b

/-- How many of the three operations on `a` and `b`, by the machine code, by `Fast.Ref`, and as they were
written in Bls12381, agree all three ways. -/
def againstOld (a b : Fp) : Nat :=
  let inv : UInt64 := 0x89f3fffcfffcfffd
  let m := Fast.mulMont6 a b p inv
  let mr := Fast.Ref.mulMont6 a b p inv
  let mo := Old.fmul a b
  let s := Fast.addMod6 a b p
  let sr := Fast.Ref.addMod6 a b p
  let so := Old.fadd a b
  let d := Fast.subMod6 a b p
  let dr := Fast.Ref.subMod6 a b p
  let d0 := Old.fsub a b
  (if eq6 m mr && eq6 m mo then 1 else 0) + (if eq6 s sr && eq6 s so then 1 else 0)
    + (if eq6 d dr && eq6 d d0 then 1 else 0)

def againstRef (a b m : Fp) (inv : UInt64) : Nat :=
  (if eq6 (Fast.mulMont6 a b m inv) (Fast.Ref.mulMont6 a b m inv) then 1 else 0)
    + (if eq6 (Fast.addMod6 a b m) (Fast.Ref.addMod6 a b m) then 1 else 0)
    + (if eq6 (Fast.subMod6 a b m) (Fast.Ref.subMod6 a b m) then 1 else 0)

/-- `n` random pairs, the top words masked by `top` (and then below p, if `belowP`): how many agree, and the
next state. -/
def randomPairs (s0 top : UInt64) (belowP : Bool) (n : Nat) : UInt64 × Nat := Id.run do
  let mut s := s0
  let mut agree := 0
  for _ in [0:n] do
    let ra := words s top
    let rb := words ra.1 top
    s := rb.1
    let mut a := ra.2
    let mut b := rb.2
    if belowP then
      if atLeast a p then a := subRaw a p
      if atLeast b p then b := subRaw b p
    agree := agree + againstOld a b
  return (s, agree)

def main : IO Unit := do
  IO.println s!"the processor has mulx and adcx/adox: {Fast.adx}"
  let es := edges
  let mut agree := 0
  for a in es do
    for b in es do
      agree := agree + againstOld a b
  IO.println s!"edges ({es.size} numbers), every pair, × + −: {agree} of {3 * es.size * es.size} the same three ways"
  let r1 := randomPairs 381 0x1fffffffffffffff true 20000
  IO.println s!"random below p, 20000 pairs, × + −: {r1.2} of 60000 the same three ways"
  let r2 := randomPairs r1.1 0x1fffffffffffffff false 20000
  IO.println s!"random below 2^381, 20000 pairs, × + −: {r2.2} of 60000 the same three ways"
  let r3 := randomPairs r2.1 ones false 20000
  IO.println s!"random below 2^384, 20000 pairs, × + −: {r3.2} of 60000 the same three ways"
  -- a chain fed back into itself, as a pairing does
  let mut x := one
  let mut y := small 3
  let mut xo := one
  let mut yo := small 3
  for _ in [0:100000] do
    x := fmul x y
    y := fsub (fadd y x) one
    xo := Old.fmul xo yo
    yo := Old.fsub (Old.fadd yo xo) one
  IO.println s!"a chain of 100000 × + −: {if eq6 x xo && eq6 y yo then "the same" else "not the same"}"
  -- other moduli: random odd ones below 2^384, with −m⁻¹, and one in four with a wrong number in its place
  let mut s := r3.1
  agree := 0
  for k in [0:200] do
    let rm := words s ones
    let m := rm.2.set 0 (rm.2[0] ||| 1)
    let inv := if k % 4 == 3 then m[1] else negInv m[0]
    s := rm.1
    for _ in [0:50] do
      let ra := words s ones
      let rb := words ra.1 ones
      s := rb.1
      agree := agree + againstRef ra.2 rb.2 m inv
  IO.println s!"other moduli (200, one in four with a wrong inverse), 50 pairs each, × + −: {agree} of 30000 the same both ways"
