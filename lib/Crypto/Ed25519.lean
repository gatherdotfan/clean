import Fast
import Crypto.Sha512
import Encoding.Hex

/-!
# Ed25519 (RFC 8032), strict verification

Solana signs everything with Ed25519: transactions, gossip records, pings.
This file implements the curve from scratch: field arithmetic modulo
p = 2^255 - 19, the twisted Edwards group law in extended coordinates,
point (de)compression, scalar reduction modulo the group order, signing and
verification.

Verification follows the *strict* rules Solana validators apply
(`ed25519-dalek`'s `verify_strict`): the scalar `S` must be canonical and
neither the public key nor `R` may be a small-order point.

Field elements are five limbs in radix 2^51. A product of two limbs takes 128 bits: `Fast.mulHi` gives
its high half, which `leanc` turns into a single `mul` instruction. Since 255 = 5 · 51, the wrap-around
constant is simply 2^255 mod p = 19.
-/

namespace Ed25519

/-- An element of GF(2^255 - 19): `l0 + l1*2^51 + l2*2^102 + l3*2^153 + l4*2^204`.
Invariant maintained by every operation: each limb is below `2^51 + 2^13`. -/
structure Fe where
  l0 : UInt64
  l1 : UInt64
  l2 : UInt64
  l3 : UInt64
  l4 : UInt64
  deriving Inhabited

namespace Fe

def mask51 : UInt64 := 0x7ffffffffffff

def zero : Fe := ⟨0, 0, 0, 0, 0⟩
def one : Fe := ⟨1, 0, 0, 0, 0⟩

/-! The arithmetic itself is `Ref`'s, in plain Lean, as the official toolchain runs it. `leanc` puts machine code
in the place of `Machine`'s four (leanc/code/fe25519.py writes it), which give the same five words as `Ref`'s
for every input, those for which the Lean lets a word wrap around included; that code needs BMI2, so `mul`,
`sq`, `add` and `sub` take `Machine`'s when `Fast.bmi2` says the processor has it and `Ref`'s otherwise. -/

namespace Ref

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

end Ref

namespace Machine

/-- `Ref.mul`, in machine code under `leanc`. -/
def mul (a b : Fe) : Fe := Ref.mul a b

/-- `Ref.sq`, in machine code under `leanc`. -/
def sq (a : Fe) : Fe := Ref.sq a

/-- `Ref.add`, in machine code under `leanc`. -/
def add (a b : Fe) : Fe := Ref.add a b

/-- `Ref.sub`, in machine code under `leanc`. -/
def sub (a b : Fe) : Fe := Ref.sub a b

end Machine

@[inline] def add (a b : Fe) : Fe := if Fast.bmi2 then Machine.add a b else Ref.add a b

/-- `a - b`. -/
@[inline] def sub (a b : Fe) : Fe := if Fast.bmi2 then Machine.sub a b else Ref.sub a b

def neg (a : Fe) : Fe := sub zero a

@[inline] def mul (a b : Fe) : Fe := if Fast.bmi2 then Machine.mul a b else Ref.mul a b

@[inline] def sq (a : Fe) : Fe := if Fast.bmi2 then Machine.sq a else Ref.sq a

/-- `a^(2^n)`. -/
def sqn (a : Fe) (n : Nat) : Fe := Id.run do
  let mut r := a
  for _ in [0:n] do
    r := sq r
  return r

/-- `a^(2^250 - 1)`, the shared prefix of the inversion and square-root chains. -/
def pow250 (a : Fe) : Fe :=
  let a2 := sq a
  let a9 := mul a (sqn a2 2)
  let a11 := mul a2 a9
  let x5 := mul a9 (sq a11)
  let x10 := mul (sqn x5 5) x5
  let x20 := mul (sqn x10 10) x10
  let x40 := mul (sqn x20 20) x20
  let x50 := mul (sqn x40 10) x10
  let x100 := mul (sqn x50 50) x50
  let x200 := mul (sqn x100 100) x100
  mul (sqn x200 50) x50

/-- `a^(p - 2) = a^(2^255 - 21)`: the inverse, by Fermat. -/
def invert (a : Fe) : Fe :=
  let a2 := sq a
  let a9 := mul a (sqn a2 2)
  let a11 := mul a2 a9
  mul (sqn (pow250 a) 5) a11

/-- `a^((p - 5) / 8) = a^(2^252 - 3)`, used to take square roots. -/
def pow22523 (a : Fe) : Fe := mul (sqn (pow250 a) 2) a

/-- Decodes 32 little-endian bytes, ignoring the top bit (bit 255). -/
def fromBytes (b : ByteArray) : Fe :=
  let w0 := Fast.le64 b 0
  let w1 := Fast.le64 b 8
  let w2 := Fast.le64 b 16
  let w3 := Fast.le64 b 24 &&& 0x7fffffffffffffff
  ⟨w0 &&& mask51,
   ((w0 >>> 51) ||| (w1 <<< 13)) &&& mask51,
   ((w1 >>> 38) ||| (w2 <<< 26)) &&& mask51,
   ((w2 >>> 25) ||| (w3 <<< 39)) &&& mask51,
   w3 >>> 12⟩

/-- One pass of carries from the lowest limb up: every limb but the top one below 2^51. -/
def chain (a : Fe) : Fe :=
  let l1 := a.l1 + (a.l0 >>> 51)
  let l2 := a.l2 + (l1 >>> 51)
  let l3 := a.l3 + (l2 >>> 51)
  let l4 := a.l4 + (l3 >>> 51)
  ⟨a.l0 &&& mask51, l1 &&& mask51, l2 &&& mask51, l3 &&& mask51, l4⟩

/-- The same number fully reduced modulo p: each limb below 2^51. -/
def reduced (a : Fe) : Fe :=
  let s := chain a
  -- bits 255 and up wrap around times 19
  let top := s.l4 >>> 51
  let s := chain { s with l0 := s.l0 + 19 * top, l4 := s.l4 &&& mask51 }
  -- now the value is below 2p; q = 1 exactly when it is at least p
  let q := (s.l0 + 19) >>> 51
  let q := (s.l1 + q) >>> 51
  let q := (s.l2 + q) >>> 51
  let q := (s.l3 + q) >>> 51
  let q := (s.l4 + q) >>> 51
  let s := chain { s with l0 := s.l0 + 19 * q }
  { s with l4 := s.l4 &&& mask51 }

/-- A reduced number as 32 little-endian bytes (five times 51 bits, packed into four words), with `sign`
as the top bit. -/
def pack (a : Fe) (sign : UInt64) : ByteArray :=
  let w0 := a.l0 ||| (a.l1 <<< 51)
  let w1 := (a.l1 >>> 13) ||| (a.l2 <<< 38)
  let w2 := (a.l2 >>> 26) ||| (a.l3 <<< 25)
  let w3 := (a.l3 >>> 39) ||| (a.l4 <<< 12) ||| (sign <<< 63)
  Fast.push64 (Fast.push64 (Fast.push64 (Fast.push64 (ByteArray.emptyWithCapacity 32) w0) w1) w2) w3

/-- The canonical 32-byte little-endian encoding (fully reduced modulo p). -/
def toBytes (a : Fe) : ByteArray := pack (reduced a) 0

def isZero (a : Fe) : Bool :=
  let r := reduced a
  r.l0 ||| r.l1 ||| r.l2 ||| r.l3 ||| r.l4 == 0

def eq (a b : Fe) : Bool := isZero (sub a b)

/-- "Negative" means the canonical encoding is odd (RFC 8032, section 5.1.2). -/
def isNegative (a : Fe) : Bool := (reduced a).l0 &&& 1 == 1

end Fe

/-- The curve constant d = -121665/121666. -/
def d : Fe := Fe.fromBytes (Hex.decode "a3785913ca4deb75abd841414d0a700098e879777940c78c73fe6f2bee6c0352")
def d2 : Fe := Fe.add d d
/-- A square root of -1 modulo p. -/
def sqrtM1 : Fe := Fe.fromBytes (Hex.decode "b0a00e4a271beec478e42fad0618432fa7d7fb3d99004d2b0bdfc14f8024832b")

/-- A curve point in extended coordinates: x = X/Z, y = Y/Z, T = XY/Z. -/
structure Point where
  x : Fe
  y : Fe
  z : Fe
  t : Fe
  deriving Inhabited

namespace Point

def identity : Point := ⟨Fe.zero, Fe.one, Fe.one, Fe.zero⟩

/-- Unified addition (RFC 8032, section 5.1.4). -/
def add (p q : Point) : Point :=
  let a := Fe.mul (Fe.sub p.y p.x) (Fe.sub q.y q.x)
  let b := Fe.mul (Fe.add p.y p.x) (Fe.add q.y q.x)
  let c := Fe.mul (Fe.mul p.t d2) q.t
  let zz := Fe.mul p.z q.z
  let dd := Fe.add zz zz
  let e := Fe.sub b a
  let f := Fe.sub dd c
  let g := Fe.add dd c
  let h := Fe.add b a
  ⟨Fe.mul e f, Fe.mul g h, Fe.mul f g, Fe.mul e h⟩

/-- Doubling (RFC 8032, section 5.1.4). -/
def dbl (p : Point) : Point :=
  let a := Fe.sq p.x
  let b := Fe.sq p.y
  let zz := Fe.sq p.z
  let c := Fe.add zz zz
  let h := Fe.add a b
  let xy := Fe.add p.x p.y
  let e := Fe.sub h (Fe.sq xy)
  let g := Fe.sub a b
  let f := Fe.add c g
  ⟨Fe.mul e f, Fe.mul g h, Fe.mul f g, Fe.mul e h⟩

def neg (p : Point) : Point := ⟨Fe.neg p.x, p.y, p.z, Fe.neg p.t⟩

/-- The 32-byte compressed encoding: y with the sign of x in the top bit. -/
def encode (p : Point) : ByteArray :=
  let zi := Fe.invert p.z
  let x := Fe.mul p.x zi
  let y := Fe.mul p.y zi
  Fe.pack (Fe.reduced y) (if Fe.isNegative x then 1 else 0)

/-- Decompression: recovers x from y by solving x^2 = (y^2 - 1) / (d y^2 + 1).
Returns `none` when the bytes are not a point on the curve. -/
def decode (b : ByteArray) : Option Point :=
  if h : b.size = 32 then
    let y := Fe.fromBytes b
    let yy := Fe.sq y
    let u := Fe.sub yy Fe.one
    let v := Fe.add (Fe.mul d yy) Fe.one
    let v3 := Fe.mul (Fe.sq v) v
    let v7 := Fe.mul (Fe.sq v3) v
    let x := Fe.mul (Fe.mul u v3) (Fe.pow22523 (Fe.mul u v7))
    let vxx := Fe.mul v (Fe.sq x)
    let wantNeg := b[31]'(by omega) >>> 7 == 1
    if Fe.eq vxx u then
      let x := if Fe.isNegative x != wantNeg then Fe.neg x else x
      some ⟨x, y, Fe.one, Fe.mul x y⟩
    else if Fe.eq vxx (Fe.neg u) then
      let x := Fe.mul x sqrtM1
      let x := if Fe.isNegative x != wantNeg then Fe.neg x else x
      some ⟨x, y, Fe.one, Fe.mul x y⟩
    else none
  else none

/-- Is the number `a` (below p = 2²⁵⁵ − 19, as four 64-bit words, least significant first) a square of
something other than zero? By the Jacobi symbol, which needs only halvings, subtractions and a look at
the low bits: far cheaper than raising `a` to a power, which is the other way to tell. -/
def isSquare (w0 w1 w2 w3 : UInt64) : Bool := Id.run do
  let mut a0 := Fast.hot w0
  let mut a1 := w1
  let mut a2 := w2
  let mut a3 := w3
  let mut n0 : UInt64 := Fast.hot 0xFFFFFFFFFFFFFFED
  let mut n1 : UInt64 := 0xFFFFFFFFFFFFFFFF
  let mut n2 : UInt64 := 0xFFFFFFFFFFFFFFFF
  let mut n3 : UInt64 := 0x7FFFFFFFFFFFFFFF
  -- the symbol so far: true for +1
  let mut plus := true
  for _ in [0:1200] do
    if a0 ||| a1 ||| a2 ||| a3 == 0 then
      break
    if a0 &&& 1 == 0 then
      -- (2/n) is −1 when n is 3 or 5 modulo 8
      a0 := (a0 >>> 1) ||| (a1 <<< 63)
      a1 := (a1 >>> 1) ||| (a2 <<< 63)
      a2 := (a2 >>> 1) ||| (a3 <<< 63)
      a3 := a3 >>> 1
      let r := n0 &&& 7
      if r == 3 || r == 5 then
        plus := !plus
    else
      -- both odd: the larger first (swapping flips the sign when both are 3 modulo 4), then subtract
      let less := if a3 != n3 then a3 < n3 else if a2 != n2 then a2 < n2 else if a1 != n1 then a1 < n1 else a0 < n0
      if less then
        if a0 &&& 3 == 3 && n0 &&& 3 == 3 then
          plus := !plus
        let t0 := a0
        let t1 := a1
        let t2 := a2
        let t3 := a3
        a0 := n0
        a1 := n1
        a2 := n2
        a3 := n3
        n0 := t0
        n1 := t1
        n2 := t2
        n3 := t3
      let b0 : UInt64 := if a0 < n0 then 1 else 0
      let b1 : UInt64 := if a1 < n1 || (a1 == n1 && b0 == 1) then 1 else 0
      let b2 : UInt64 := if a2 < n2 || (a2 == n2 && b1 == 1) then 1 else 0
      a0 := a0 - n0
      a1 := a1 - n1 - b0
      a2 := a2 - n2 - b1
      a3 := a3 - n3 - b2
  return plus && n0 == 1 && n1 ||| n2 ||| n3 == 0

/-- Are these 32 bytes a point of the curve? The same answer as `(decode b).isSome`, without finding the
point: there is an `x` exactly when (y² − 1)/(d·y² + 1) is zero or a square, and a quotient is a square
when the product is. -/
def isOnCurve (b : ByteArray) : Bool :=
  if b.size != 32 then false
  else
    let y := Fe.fromBytes b
    let yy := Fe.sq y
    let u := Fe.sub yy Fe.one
    let v := Fe.add (Fe.mul d yy) Fe.one
    let product := Fe.toBytes (Fe.mul u v)
    let w0 := Fast.le64 product 0
    let w1 := Fast.le64 product 8
    let w2 := Fast.le64 product 16
    let w3 := Fast.le64 product 24
    w0 ||| w1 ||| w2 ||| w3 == 0 || isSquare w0 w1 w2 w3

/-- True when 8P is the identity, i.e. P lies in the small torsion subgroup. -/
def isSmallOrder (p : Point) : Bool :=
  let q := dbl (dbl (dbl p))
  Fe.isZero q.x && Fe.eq q.y q.z

/-- Multiples 0P .. 15P, for 4-bit windowed scalar multiplication. -/
def table (p : Point) : Array Point := Id.run do
  let mut t : Vector Point 16 := Vector.replicate 16 identity
  for h : i in [1:16] do
    have : i < 16 := h.upper
    have : i - 1 < 16 := by omega
    t := t.set i (add t[i - 1] p)
  return t.toArray

end Point

/-! Ristretto: the same curve with its cofactor divided out, so that every 32-byte encoding names
exactly one element of a group of prime order (RFC 9496). The elements are points as above; only how
they are written down differs. -/
namespace Ristretto

def invSqrtAMinusD : Fe := Fe.fromBytes (Hex.decode "ea405d80aafdc899be72415a17162f9d40d801fe917bc216a2fcafcf05896c78")

/-- The square root of `u / v` if it has one (then `true`), else of `i · u / v`; never the negative one. -/
def sqrtRatio (u v : Fe) : Bool × Fe :=
  let v3 := Fe.mul (Fe.sq v) v
  let r := Fe.mul (Fe.mul u v3) (Fe.pow22523 (Fe.mul u (Fe.mul (Fe.sq v3) v)))
  let check := Fe.mul v (Fe.sq r)
  let flipped := Fe.eq check (Fe.neg u)
  let root := if flipped || Fe.eq check (Fe.neg (Fe.mul u sqrtM1)) then Fe.mul sqrtM1 r else r
  (Fe.eq check u || flipped, if Fe.isNegative root then Fe.neg root else root)

def decode (b : ByteArray) : Option Point :=
  let s := Fe.fromBytes b
  if b.size != 32 || Fe.toBytes s != b || Fe.isNegative s then none
  else
    let u1 := Fe.sub Fe.one (Fe.sq s)
    let u2 := Fe.add Fe.one (Fe.sq s)
    let v := Fe.sub (Fe.neg (Fe.mul d (Fe.sq u1))) (Fe.sq u2)
    let (square, inverse) := sqrtRatio Fe.one (Fe.mul v (Fe.sq u2))
    let twice := Fe.mul (Fe.add s s) (Fe.mul inverse u2)
    let x := if Fe.isNegative twice then Fe.neg twice else twice
    let y := Fe.mul u1 (Fe.mul (Fe.mul inverse (Fe.mul inverse u2)) v)
    if !square || Fe.isNegative (Fe.mul x y) || Fe.isZero y then none else some ⟨x, y, Fe.one, Fe.mul x y⟩

def encode (p : Point) : ByteArray :=
  let u1 := Fe.mul (Fe.add p.z p.y) (Fe.sub p.z p.y)
  let u2 := Fe.mul p.x p.y
  let (_, inverse) := sqrtRatio Fe.one (Fe.mul u1 (Fe.sq u2))
  let den1 := Fe.mul inverse u1
  let den2 := Fe.mul inverse u2
  let zInverse := Fe.mul (Fe.mul den1 den2) p.t
  let rotate := Fe.isNegative (Fe.mul p.t zInverse)
  let x := if rotate then Fe.mul p.y sqrtM1 else p.x
  let y := if rotate then Fe.mul p.x sqrtM1 else p.y
  let s := Fe.mul (if rotate then Fe.mul den1 invSqrtAMinusD else den2) (Fe.sub p.z (if Fe.isNegative (Fe.mul x zInverse) then Fe.neg y else y))
  Fe.toBytes (if Fe.isNegative s then Fe.neg s else s)

def sqrtADMinusOne : Fe := Fe.fromBytes (Hex.decode "1b2e7b49a0f6977ebd54781b0c8e9daffdd1f531c9fc3c0fac48832bbf316937")

/-- The map from any number modulo p to a group element (Elligator 2, as RFC 9496 gives it). -/
def map (t : Fe) : Point :=
  let r := Fe.mul sqrtM1 (Fe.sq t)
  let u := Fe.mul (Fe.add r Fe.one) (Fe.sub Fe.one (Fe.sq d))
  let v := Fe.mul (Fe.sub (Fe.neg Fe.one) (Fe.mul r d)) (Fe.add r d)
  let (square, root) := sqrtRatio u v
  let other := Fe.mul root t
  let s := if square then root else if Fe.isNegative other then other else Fe.neg other
  let c := if square then Fe.neg Fe.one else r
  let n := Fe.sub (Fe.mul (Fe.mul c (Fe.sub r Fe.one)) (Fe.sq (Fe.sub d Fe.one))) v
  let w0 := Fe.mul (Fe.add s s) v
  let w1 := Fe.mul n sqrtADMinusOne
  let w2 := Fe.sub Fe.one (Fe.sq s)
  let w3 := Fe.add Fe.one (Fe.sq s)
  ⟨Fe.mul w0 w3, Fe.mul w2 w1, Fe.mul w1 w3, Fe.mul w0 w2⟩

/-- A group element from 64 uniform bytes: each half mapped, and the two added. -/
def fromUniform (b : ByteArray) : Point :=
  Point.add (map (Fe.fromBytes (b.extract 0 32))) (map (Fe.fromBytes (b.extract 32 64)))

end Ristretto

/-- The base point B: y = 4/5 with x positive. -/
def basePoint : Point :=
  match Point.decode (Hex.decode "5866666666666666666666666666666666666666666666666666666666666666") with
  | some p => p
  | none => Point.identity

def baseTable : Array Point := Point.table basePoint

theorem below16 (x : UInt64) : (x &&& 15).toNat < 16 :=
  Nat.lt_of_le_of_lt (by rw [UInt64.toNat_and]; exact Nat.and_le_right) (by decide)

/-- The `i`-th 4-bit digit of a little-endian scalar. -/
def nibble (s : ByteArray) (i : Nat) : Nat := ((Fast.byte s (i / 2) >>> (4 * (i % 2)).toUInt64) &&& 15).toNat

theorem nibble_lt (s : ByteArray) (i : Nat) : nibble s i < 16 := below16 _

/-- `[s]P + [k]Q` with one shared doubling chain (Straus' trick), given the
window tables of P and Q. Scalars are 32 little-endian bytes. -/
def doubleScalarMul (s : ByteArray) (tp : Array Point) (k : ByteArray) (tq : Array Point) : Point := Id.run do
  let mut r := Point.identity
  if h : tp.size = 16 ∧ tq.size = 16 then
    for i in [0:64] do
      let j := 63 - i
      r := Point.dbl (Point.dbl (Point.dbl (Point.dbl r)))
      let ns := nibble s j
      let nk := nibble k j
      have : ns < tp.size := by have := nibble_lt s j; omega
      have : nk < tq.size := by have := nibble_lt k j; omega
      if ns != 0 then
        r := Point.add r tp[ns]
      if nk != 0 then
        r := Point.add r tq[nk]
  return r

/-- `[s]B` for the base point. -/
def scalarMulBase (s : ByteArray) : Point := Id.run do
  let t := baseTable
  let mut r := Point.identity
  if h : t.size = 16 then
    for i in [0:64] do
      let j := 63 - i
      r := Point.dbl (Point.dbl (Point.dbl (Point.dbl r)))
      let ns := nibble s j
      have : ns < t.size := by have := nibble_lt s j; omega
      if ns != 0 then
        r := Point.add r t[ns]
  return r

/-! Verification's `[S]B − [k]A` with fewer field operations than `doubleScalarMul`: every number
involved is public, so the work may depend on the scalars' digits.

* The scalars are written in width-w non-adjacent form (wNAF): digits that are zero or odd, with at
  least w − 1 zeros after each nonzero one. About one digit in w + 1 is nonzero, against fifteen in
  sixteen of the 4-bit windows, and each nonzero digit costs an addition.
* B's odd multiples B, 3B, ..., 127B (w = 8) are computed once; A's, A to 15A (w = 5), once a signature.
  Both are kept ready to be added (`Cached`), with 2d·T already multiplied out.
* A doubling that is followed by another doubling skips T, which only an addition reads: one
  multiplication fewer. -/

/-- A point halfway through an addition or a doubling: X = E·F, Y = G·H, Z = F·G, T = E·H. -/
structure Completed where
  e : Fe
  f : Fe
  g : Fe
  h : Fe

/-- A point without T, enough to be doubled: x = X/Z, y = Y/Z. -/
structure Proj where
  x : Fe
  y : Fe
  z : Fe

/-- A point made ready to be added: Y + X, Y − X, 2Z and 2d·T. -/
structure Cached where
  yPlusX : Fe
  yMinusX : Fe
  z2 : Fe
  t2d : Fe

/-! The point operations a signature check repeats, `Proj.dbl`, `Completed.toProj` and `.toPoint`, and
`Point.addCached` and `.subCached`, are `Ref`'s, in plain Lean, as the official toolchain runs them. `leanc` puts
machine code in the place of `Machine`'s (leanc/code/ed25519_points.py writes it): each is one routine that does
the field operations of `Ref`'s, as `Fe.Machine`'s do them, with what is in between kept in its own frame instead
of in new field elements. It needs BMI2, as `Fe.Machine`'s do, so the five take `Machine`'s when `Fast.bmi2`
says the processor has it and `Ref`'s otherwise. -/

namespace Completed

namespace Ref

def toProj (c : Completed) : Proj := ⟨Fe.mul c.e c.f, Fe.mul c.g c.h, Fe.mul c.f c.g⟩

def toPoint (c : Completed) : Point := ⟨Fe.mul c.e c.f, Fe.mul c.g c.h, Fe.mul c.f c.g, Fe.mul c.e c.h⟩

end Ref

namespace Machine

/-- `Ref.toProj`, in machine code under `leanc`. -/
def toProj (c : Completed) : Proj := Ref.toProj c

/-- `Ref.toPoint`, in machine code under `leanc`. -/
def toPoint (c : Completed) : Point := Ref.toPoint c

end Machine

@[inline] def toProj (c : Completed) : Proj := if Fast.bmi2 then Machine.toProj c else Ref.toProj c

@[inline] def toPoint (c : Completed) : Point := if Fast.bmi2 then Machine.toPoint c else Ref.toPoint c

end Completed

/-- Doubling (RFC 8032, section 5.1.4), the same formulas as `Point.dbl`, which reads no T either. -/
def Proj.Ref.dbl (p : Proj) : Completed :=
  let a := Fe.sq p.x
  let b := Fe.sq p.y
  let zz := Fe.sq p.z
  let c := Fe.add zz zz
  let h := Fe.add a b
  let xy := Fe.add p.x p.y
  let e := Fe.sub h (Fe.sq xy)
  let g := Fe.sub a b
  let f := Fe.add c g
  ⟨e, f, g, h⟩

/-- `Proj.Ref.dbl`, in machine code under `leanc`. -/
def Proj.Machine.dbl (p : Proj) : Completed := Proj.Ref.dbl p

@[inline] def Proj.dbl (p : Proj) : Completed := if Fast.bmi2 then Proj.Machine.dbl p else Proj.Ref.dbl p

def Point.toCached (p : Point) : Cached := ⟨Fe.add p.y p.x, Fe.sub p.y p.x, Fe.add p.z p.z, Fe.mul p.t d2⟩

/-- `p + q`: the unified addition of `Point.add`, with q's part of it done beforehand. -/
def Point.Ref.addCached (p : Point) (q : Cached) : Completed :=
  let a := Fe.mul (Fe.sub p.y p.x) q.yMinusX
  let b := Fe.mul (Fe.add p.y p.x) q.yPlusX
  let c := Fe.mul p.t q.t2d
  let dd := Fe.mul p.z q.z2
  ⟨Fe.sub b a, Fe.sub dd c, Fe.add dd c, Fe.add b a⟩

/-- `p − q`: the same with −q = (−X, Y, Z, −T), whose Y + X and Y − X trade places and whose 2d·T
changes sign. -/
def Point.Ref.subCached (p : Point) (q : Cached) : Completed :=
  let a := Fe.mul (Fe.sub p.y p.x) q.yPlusX
  let b := Fe.mul (Fe.add p.y p.x) q.yMinusX
  let c := Fe.mul p.t q.t2d
  let dd := Fe.mul p.z q.z2
  ⟨Fe.sub b a, Fe.add dd c, Fe.sub dd c, Fe.add b a⟩

/-- `Point.Ref.addCached`, in machine code under `leanc`. -/
def Point.Machine.addCached (p : Point) (q : Cached) : Completed := Point.Ref.addCached p q

/-- `Point.Ref.subCached`, in machine code under `leanc`. -/
def Point.Machine.subCached (p : Point) (q : Cached) : Completed := Point.Ref.subCached p q

@[inline] def Point.addCached (p : Point) (q : Cached) : Completed :=
  if Fast.bmi2 then Point.Machine.addCached p q else Point.Ref.addCached p q

@[inline] def Point.subCached (p : Point) (q : Cached) : Completed :=
  if Fast.bmi2 then Point.Machine.subCached p q else Point.Ref.subCached p q

/-- `P, 3P, 5P, ..., (2n − 1)P`, ready to be added. -/
def Point.oddMultiples (p : Point) (n : Nat) : Array Cached := Id.run do
  let twice := (Point.dbl p).toCached
  let mut cur := p
  let mut t : Array Cached := Array.emptyWithCapacity n
  for i in [0:n] do
    t := t.push cur.toCached
    if i + 1 < n then
      cur := (cur.addCached twice).toPoint
  return t

/-- B, 3B, ..., 127B: the table for B's width-8 digits. -/
def baseOdd : Array Cached := Point.oddMultiples basePoint 64

/-- The width-`w` non-adjacent form of a scalar below 2^255 (32 little-endian bytes), `w` from 2 to 8:
digit i is the coefficient of 2^i, zero or odd with absolute value below 2^(w − 1). A digit d is
stored as 2|d|, plus one when d is negative, so that `>>> 2` gives its place in a table of odd
multiples. (As `non_adjacent_form` in curve25519-dalek.) -/
def naf (s : ByteArray) (w : Nat) : Vector UInt64 256 := Id.run do
  let width : UInt64 := (1 : UInt64) <<< w.toUInt64
  let mask := width - 1
  let mut out : Vector UInt64 256 := Vector.replicate 256 0
  let mut pos := 0
  let mut carry : UInt64 := 0
  -- each step moves on by at least one bit
  for _ in [0:256] do
    if h : pos < 256 then
      let i := pos / 64
      let bit := pos % 64
      let low := Fast.le64 s (8 * i) >>> bit.toUInt64
      -- the window runs into the next word
      let bits := if bit + w > 64 then low ||| (Fast.le64 s (8 * i + 8) <<< (64 - bit).toUInt64) else low
      let window := carry + (bits &&& mask)
      if window &&& 1 == 0 then
        pos := pos + 1
      else
        if window < width / 2 then
          carry := 0
          out := out.set pos (window <<< 1)
        else
          carry := 1
          out := out.set pos (((width - window) <<< 1) ||| 1)
        pos := pos + w
  return out

/-- Adds digit `d` (as `naf` stores it) times the point whose odd multiples are `t`. -/
def addDigit (c : Completed) (d : UInt64) (t : Array Cached) : Completed :=
  let i := (d >>> 2).toNat
  if d == 0 then c
  else if h : i < t.size then
    if d &&& 1 == 0 then c.toPoint.addCached t[i] else c.toPoint.subCached t[i]
  else c

/-- `[s]B + [k]P` for the base point B, given P's odd multiples to 15P (`Point.oddMultiples P 8`);
both scalars below 2^253, as 32 little-endian bytes. Variable time. -/
def doubleScalarMulVartime (s k : ByteArray) (tp : Array Cached) : Proj := Id.run do
  let ds := naf s 8
  let dk := naf k 5
  let mut r : Proj := ⟨Fe.zero, Fe.one, Fe.one⟩
  -- from the highest nonzero digit down (doubling the identity before it would change nothing)
  let mut started := false
  for j in [0:256] do
    let i := 255 - j
    have : i < 256 := by omega
    if started || ds[i] != 0 || dk[i] != 0 then
      started := true
      let c := addDigit (addDigit r.dbl dk[i] tp) ds[i] baseOdd
      r := c.toProj
  return r

-- ------------------------------------------------------------------ scalars
--
-- The group order L = 2^252 + 27742317777372353535851937790883648493,
-- as four little-endian 64-bit words.

def l0 : UInt64 := 0x5812631a5cf5d3ed
def l1 : UInt64 := 0x14def9dea2f79cd6
def l3 : UInt64 := 0x1000000000000000

/-- `r >= L` for a 256-bit value given as four words. -/
def geL (r0 r1 r2 r3 : UInt64) : Bool :=
  if r3 != l3 then r3 > l3
  else if r2 != 0 then true
  else if r1 != l1 then r1 > l1
  else r0 >= l0

def words (r0 r1 r2 r3 : UInt64) : ByteArray :=
  Fast.push64 (Fast.push64 (Fast.push64 (Fast.push64 (ByteArray.emptyWithCapacity 32) r0) r1) r2) r3

/-- Reduces a little-endian integer of any length modulo L, one bit at a time. -/
def scReduce (h : ByteArray) : ByteArray := Id.run do
  let mut r0 : UInt64 := 0
  let mut r1 : UInt64 := 0
  let mut r2 : UInt64 := 0
  let mut r3 : UInt64 := 0
  -- most significant bit first: the bytes from the last, each from its top bit
  for hk : k in [0:h.size] do
    have : k < h.size := hk.upper
    have : h.size - 1 - k < h.size := by omega
    let byte := h[h.size - 1 - k]
    for j in [0:8] do
      let b := ((byte >>> (7 - j).toUInt8) &&& 1).toUInt64
      -- r := 2r + b   (r < L < 2^253, so this fits in 256 bits)
      r3 := (r3 <<< 1) ||| (r2 >>> 63)
      r2 := (r2 <<< 1) ||| (r1 >>> 63)
      r1 := (r1 <<< 1) ||| (r0 >>> 63)
      r0 := (r0 <<< 1) ||| b
      if geL r0 r1 r2 r3 then
        -- r := r - L, with borrows
        let b0 : UInt64 := if r0 < l0 then 1 else 0
        let t1 := r1 - l1
        let b1 : UInt64 := if r1 < l1 || t1 < b0 then 1 else 0
        let b2 : UInt64 := if r2 < b1 then 1 else 0
        r0 := r0 - l0
        r1 := t1 - b0
        r2 := r2 - b1
        r3 := r3 - l3 - b2
  return words r0 r1 r2 r3

/-- A canonical scalar is one already reduced modulo L. -/
def scIsCanonical (s : ByteArray) : Bool :=
  !(geL (Fast.le64 s 0) (Fast.le64 s 8) (Fast.le64 s 16) (Fast.le64 s 24))

/-- `(a * b + c) mod L` for 32-byte little-endian scalars. -/
def scMulAdd (a b c : ByteArray) : ByteArray := Id.run do
  if h : a.size ≥ 32 ∧ b.size ≥ 32 ∧ c.size ≥ 32 then
    -- schoolbook product over bytes: column sums stay far below 2^64
    let mut acc : Vector UInt64 65 := Vector.replicate 65 0
    for hi : i in [0:32] do
      have : i < 32 := hi.upper
      for hj : j in [0:32] do
        have : j < 32 := hj.upper
        have : i + j < 65 := by omega
        have : i < a.size := by omega
        have : j < b.size := by omega
        acc := acc.set (i + j) (acc[i + j] + a[i].toUInt64 * b[j].toUInt64)
    for hi : i in [0:32] do
      have : i < 65 := by have : i < 32 := hi.upper; omega
      have : i < c.size := by have : i < 32 := hi.upper; omega
      acc := acc.set i (acc[i] + c[i].toUInt64)
    let mut out := ByteArray.emptyWithCapacity 64
    let mut carry : UInt64 := 0
    for hi : i in [0:64] do
      have : i < 65 := by have : i < 64 := hi.upper; omega
      let v := acc[i] + carry
      out := out.push v.toUInt8
      carry := v >>> 8
    return scReduce out
  else
    return ByteArray.empty

def scZero : ByteArray := Hex.decode "0000000000000000000000000000000000000000000000000000000000000000"
def scOne : ByteArray := Hex.decode "0100000000000000000000000000000000000000000000000000000000000000"
/-- L − 1, which is −1 modulo L. -/
def scMinusOne : ByteArray := Hex.decode "ecd3f55c1a631258d69cf7a2def9de1400000000000000000000000000000010"

def scMul (a b : ByteArray) : ByteArray := scMulAdd a b scZero
def scAdd (a b : ByteArray) : ByteArray := scMulAdd a scOne b
def scSub (a b : ByteArray) : ByteArray := scMulAdd b scMinusOne a
def scNeg (a : ByteArray) : ByteArray := scMulAdd a scMinusOne scZero

/-- `1 / a` modulo L, as `a` to the power L − 2. -/
def scInvert (a : ByteArray) : ByteArray := Id.run do
  let power := Hex.decode "ebd3f55c1a631258d69cf7a2def9de1400000000000000000000000000000010"
  let mut r := scOne
  for i in [0:253] do
    let bit := 252 - i
    r := scMul r r
    if (Fast.byte power (bit / 8) >>> (bit % 8).toUInt64) &&& 1 == 1 then
      r := scMul r a
  return r

-- ---------------------------------------------------------------- signatures

/-- Strict Ed25519 verification of `sig` (64 bytes) over `msg` under `pk` (32 bytes), as `verify`
does it, more slowly: kept as the plain form that `verify` is tested against. -/
def verifyReference (pk sig msg : ByteArray) : Bool := Id.run do
  if pk.size != 32 || sig.size != 64 then
    return false
  let rBytes := sig.extract 0 32
  let sBytes := sig.extract 32 64
  if !(scIsCanonical sBytes) then
    return false
  match Point.decode pk with
  | none => return false
  | some a =>
    match Point.decode rBytes with
    | none => return false
    | some r =>
      if Point.isSmallOrder a || Point.isSmallOrder r then
        return false
      let k := scReduce (Sha512.hash (rBytes ++ pk ++ msg))
      -- accept iff [S]B - [k]A encodes to R
      let rr := doubleScalarMul sBytes baseTable k (Point.table (Point.neg a))
      return Point.encode rr == rBytes

/-- Strict Ed25519 verification of `sig` (64 bytes) over `msg` under `pk` (32 bytes). -/
def verify (pk sig msg : ByteArray) : Bool := Id.run do
  if pk.size != 32 || sig.size != 64 then
    return false
  let rBytes := sig.extract 0 32
  let sBytes := sig.extract 32 64
  if !(scIsCanonical sBytes) then
    return false
  match Point.decode pk with
  | none => return false
  | some a =>
    match Point.decode rBytes with
    | none => return false
    | some r =>
      if Point.isSmallOrder a || Point.isSmallOrder r then
        return false
      let k := scReduce (Sha512.hash (rBytes ++ pk ++ msg))
      let rr := doubleScalarMulVartime sBytes k (Point.oddMultiples (Point.neg a) 8)
      -- Accept iff [S]B − [k]A encodes to R. That is: R is written the one way an encoding allows
      -- (y below p, and the sign bit that of x: R has Z = 1, so this is `Point.encode R` without an
      -- inversion), and [S]B − [k]A is the point R, compared without dividing by its Z.
      return Fe.pack (Fe.reduced r.y) (if Fe.isNegative r.x then 1 else 0) == rBytes
        && Fe.eq rr.x (Fe.mul r.x rr.z) && Fe.eq rr.y (Fe.mul r.y rr.z)

/-- The secret scalar and nonce prefix derived from a 32-byte seed. -/
def expandSeed (seed : ByteArray) : ByteArray × ByteArray :=
  let h := Sha512.hash seed
  -- the first half, its lowest three bits cleared and its top two bits set to 01
  let a := words (Fast.le64 h 0 &&& 0xFFFFFFFFFFFFFFF8) (Fast.le64 h 8) (Fast.le64 h 16)
    ((Fast.le64 h 24 &&& 0x7FFFFFFFFFFFFFFF) ||| 0x4000000000000000)
  (a, h.extract 32 64)

/-- The 32-byte public key for a 32-byte seed. -/
def publicKey (seed : ByteArray) : ByteArray :=
  Point.encode (scalarMulBase (expandSeed seed).1)

/-- Signs `msg`; `pk` must be `publicKey seed`. Returns the 64-byte signature. -/
def sign (seed pk msg : ByteArray) : ByteArray :=
  let (a, pref) := expandSeed seed
  let r := scReduce (Sha512.hash (pref ++ msg))
  let rEnc := Point.encode (scalarMulBase r)
  let k := scReduce (Sha512.hash (rEnc ++ pk ++ msg))
  rEnc ++ scMulAdd k a r

end Ed25519
