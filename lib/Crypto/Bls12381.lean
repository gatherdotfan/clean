import Fast
import Crypto.Sha256
import Encoding.Hex

/-!
# The BLS12-381 curve, its pairing, and signatures that add up

Under Alpenglow validators sign their votes with BLS signatures. A key is a
point of a curve, a signature is a point of the curve's "twist" (the same
curve over pairs of numbers), and both add: the sum of many validators'
signatures of one message is a signature of it by the sum of their keys. So
one check, two pairings, tells whether two thirds of the stake voted.

A pairing takes a point of the curve and a point of the twist to a number in
a field twelve times as large, so that multiplying either point multiplies
the result's exponent. A signature `s` of a message by the key `k` is good
when the pairing of `k` with the message's point equals the pairing of the
curve's generator with `s`.

This is written to be small: one kind of point serves both curves (a point
of the plain curve is a point over pairs whose second halves are zero), and
the twelve-fold field is plain polynomials in `w` over pairs, `w⁶ = 1 + u`.
A check takes a few tens of milliseconds.
-/

namespace Bls12381

-- ------------------------------------------------- numbers modulo p (381 bits)

/-- Six 64-bit words, least significant first. Numbers are kept in Montgomery form: multiplied by 2³⁸⁴. -/
abbrev Fp := Vector UInt64 6

def p : Fp := #v[0xb9feffffffffaaab, 0x1eabfffeb153ffff, 0x6730d2a0f6b0f624, 0x64774b84f38512bf, 0x4b1ba7b6434bacd7, 0x1a0111ea397fe69a]

def zero : Fp := #v[0, 0, 0, 0, 0, 0]

def isZero (a : Fp) : Bool :=
  a[0]'(by omega) ||| a[1]'(by omega) ||| a[2]'(by omega) ||| a[3]'(by omega) ||| a[4]'(by omega) ||| a[5]'(by omega) == 0

def same (a b : Fp) : Bool := Id.run do
  for h : i in [0:6] do
    have : i < 6 := h.upper
    if a[i] != b[i] then
      return false
  return true

/-- `a ≥ b`. -/
def atLeast (a b : Fp) : Bool :=
  if a[5]'(by omega) != b[5]'(by omega) then a[5]'(by omega) > b[5]'(by omega)
  else if a[4]'(by omega) != b[4]'(by omega) then a[4]'(by omega) > b[4]'(by omega)
  else if a[3]'(by omega) != b[3]'(by omega) then a[3]'(by omega) > b[3]'(by omega)
  else if a[2]'(by omega) != b[2]'(by omega) then a[2]'(by omega) > b[2]'(by omega)
  else if a[1]'(by omega) != b[1]'(by omega) then a[1]'(by omega) > b[1]'(by omega)
  else a[0]'(by omega) >= b[0]'(by omega)

/-- `a − b`, for `a ≥ b` (otherwise modulo 2³⁸⁴). Word by word, in one go: a borrow out of a word is seen by
the word being smaller than what was taken from it. -/
def subRaw (a b : Fp) : Fp :=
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
  #v[a0 - b0, e1 - w0, e2 - w1, e3 - w2, e4 - w3, a5 - b5 - w4]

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

def fneg (a : Fp) : Fp := if isZero a then zero else subRaw p a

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

/-- A number below p, into Montgomery form and back. -/
def enter (a : Fp) : Fp :=
  fmul a #v[0xf4df1f341c341746, 0x0a76e6a609d104f1, 0x8de5476c4c95b6d5, 0x67eb88a9939d83c0, 0x9a793e85b519952d, 0x11988fe592cae3aa]
def leave (a : Fp) : Fp := fmul a #v[1, 0, 0, 0, 0, 0]

-- (These, and `number` and `coordinate` below, are inlined: where they are used, their result is then
-- plainly six words.)
@[inline] def small (n : UInt64) : Fp := enter #v[n, 0, 0, 0, 0, 0]
@[inline] def minus (n : UInt64) : Fp := fneg (small n)
def one : Fp := small 1

/-- `a` to the power `e` (an ordinary number of six words). -/
def fpow (a e : Fp) : Fp := Id.run do
  let mut r := one
  for k in [0:384] do
    let i := 383 - k
    have : i / 64 < 6 := by omega
    r := fmul r r
    if (e[i / 64] >>> (i % 64).toUInt64) &&& 1 == 1 then
      r := fmul r a
  return r

/-- The inverse: the power `p − 2`. -/
def finv (a : Fp) : Fp := fpow a (p.set 0 (p[0]'(by omega) - 2) (by omega))

/-- The power `(p + 1)/4`: since p is 3 modulo 4, a square root if there is one. -/
def fsqrt (a : Fp) : Fp :=
  fpow a #v[0xee7fbfffffffeaab, 0x07aaffffac54ffff, 0xd9cc34a83dac3d89, 0xd91dd2e13ce144af, 0x92c6e9ed90d2eb35, 0x0680447a8e5ff9a6]

/-- The power `(p − 3)/4`. Times `a` it is `fsqrt a`; where that is a root of `a` (not 0), it is that root's
inverse, since their product is the power `(p − 1)/2`, which is 1 for a square. (For 0 it is 0, as the
inverse of 0 is taken to be.) -/
def fsqrtLess (a : Fp) : Fp :=
  fpow a #v[0xee7fbfffffffeaaa, 0x07aaffffac54ffff, 0xd9cc34a83dac3d89, 0xd91dd2e13ce144af, 0x92c6e9ed90d2eb35, 0x0680447a8e5ff9a6]

/-- Is `r` a square root of `a`? -/
def isRoot (r a : Fp) : Bool := same (fmul r r) a

/-- The eight bytes at `o` as a number, most significant first (zero for those past the end). -/
def be64 (b : ByteArray) (o : Nat) : UInt64 := Id.run do
  let mut w : UInt64 := 0
  for k in [0:8] do
    w := (w <<< 8) ||| Fast.byte b (o + k)
  return w

/-- The 32 bytes at `o` as a number, most significant first (not in Montgomery form). -/
@[inline] def number (b : ByteArray) (o : Nat) : Fp := #v[be64 b (o + 24), be64 b (o + 16), be64 b (o + 8), be64 b o, 0, 0]

/-- The 48 bytes at `o` as a number, but for their top three bits (flags, where they are used). -/
@[inline] def coordinate (b : ByteArray) (o : Nat) : Fp :=
  #v[be64 b (o + 40), be64 b (o + 32), be64 b (o + 24), be64 b (o + 16), be64 b (o + 8), be64 b o &&& 0x1FFFFFFFFFFFFFFF]

def bytesOf (a : Fp) : ByteArray := Id.run do
  let v := leave a
  let mut out := ByteArray.emptyWithCapacity 48
  for i in [0:48] do
    have : (47 - i) / 8 < 6 := by omega
    out := out.push (v[(47 - i) / 8] >>> (8 * ((47 - i) % 8)).toUInt64).toUInt8
  return out

/-- Is a number larger than its negative? -/
def isLarger (v : Fp) : Bool := !(atLeast (leave (fneg v)) (leave v))

-- ------------------------------------------------- pairs of numbers: a + b·u, u² = −1

structure Fp2 where
  a : Fp
  b : Fp
  deriving Inhabited

namespace Fp2
def zero : Fp2 := ⟨Bls12381.zero, Bls12381.zero⟩
def one : Fp2 := ⟨Bls12381.one, Bls12381.zero⟩
def isZero (x : Fp2) : Bool := Bls12381.isZero x.a && Bls12381.isZero x.b
def same (x y : Fp2) : Bool := Bls12381.same x.a y.a && Bls12381.same x.b y.b
def add (x y : Fp2) : Fp2 := ⟨fadd x.a y.a, fadd x.b y.b⟩
def sub (x y : Fp2) : Fp2 := ⟨fsub x.a y.a, fsub x.b y.b⟩
def neg (x : Fp2) : Fp2 := ⟨fneg x.a, fneg x.b⟩
def conj (x : Fp2) : Fp2 := ⟨x.a, fneg x.b⟩
def twice (x : Fp2) : Fp2 := add x x
def thrice (x : Fp2) : Fp2 := add (add x x) x
def scale (x : Fp2) (k : Fp) : Fp2 := ⟨fmul x.a k, fmul x.b k⟩
def mul (x y : Fp2) : Fp2 :=
  let aa := fmul x.a y.a
  let bb := fmul x.b y.b
  ⟨fsub aa bb, fsub (fsub (fmul (fadd x.a x.b) (fadd y.a y.b)) aa) bb⟩
def sqr (x : Fp2) : Fp2 :=
  let ab := fmul x.a x.b
  ⟨fmul (fadd x.a x.b) (fsub x.a x.b), fadd ab ab⟩
/-- Times `1 + u`. -/
def timesXi (x : Fp2) : Fp2 := ⟨fsub x.a x.b, fadd x.a x.b⟩
def inv (x : Fp2) : Fp2 :=
  let norm := finv (fadd (fmul x.a x.a) (fmul x.b x.b))
  ⟨fmul x.a norm, fneg (fmul x.b norm)⟩
def pow (x : Fp2) (e : Fp) : Fp2 := Id.run do
  let mut r := one
  for k in [0:384] do
    let i := 383 - k
    have : i / 64 < 6 := by omega
    r := sqr r
    if (e[i / 64] >>> (i % 64).toUInt64) &&& 1 == 1 then
      r := mul r x
  return r

def half : Fp := finv (small 2)

/-- A square root, if there is one. -/
def sqrt (x : Fp2) : Option Fp2 := Id.run do
  if Bls12381.isZero x.b then
    -- a plain number: its root is plain, or (when it has none) a multiple of u, since u² = −1
    let r := fsqrt x.a
    if isRoot r x.a then
      return some ⟨r, Bls12381.zero⟩
    let negative := fneg x.a
    let s := fsqrt negative
    return if isRoot s negative then some ⟨Bls12381.zero, s⟩ else none
  let norm := fadd (fmul x.a x.a) (fmul x.b x.b)
  let alpha := fsqrt norm
  if !isRoot alpha norm then
    return none
  let first := fmul (fadd x.a alpha) half
  -- (`c`: the power that gives the root `r` and, halved, the inverse of `2r`)
  let mut c := fsqrtLess first
  let mut r := fmul c first
  if !isRoot r first then
    let second := fmul (fsub x.a alpha) half
    c := fsqrtLess second
    r := fmul c second
    if !isRoot r second then
      return none
  let root : Fp2 := ⟨r, fmul x.b (fmul c half)⟩
  return if same (sqr root) x then some root else none

/-- Is a number larger than its negative? (Of a point's two possible `y`, this tells which one it has.) -/
def larger (y : Fp2) : Bool := if Bls12381.isZero y.b then isLarger y.a else isLarger y.b

/-- Is a pair odd, as RFC 9380 counts it: by its first half, or by its second if the first is zero. -/
def odd (v : Fp2) : Bool := (leave v.a)[0]'(by omega) &&& 1 == 1 || (Bls12381.isZero v.a && (leave v.b)[0]'(by omega) &&& 1 == 1)
end Fp2

/-- `1 + u`: the twelve-fold field is built on a sixth root of it, `w`. -/
def xi : Fp2 := ⟨one, one⟩

/-- `w` to the power `p` is `w` times this: `(1 + u)` to the power `(p − 1)/6`. Its powers, 0 to 5. -/
def gammas : Vector Fp2 6 := Id.run do
  let g := xi.pow #v[0x49aa7ffffffff1c7, 0x051caaaa72e35555, 0xe688231ad3c82906, 0xe613e1eb7deb831f, 0x0c849bf3b5e1f223, 0x045582fc5eeaa66f]
  let mut out : Vector Fp2 6 := Vector.replicate 6 Fp2.one
  for h : i in [1:6] do
    have : i < 6 := h.upper
    have : i - 1 < 6 := by omega
    out := out.set i (out[i - 1].mul g)
  return out

-- ------------------------------------------------- points

/-- A point `(x/z², y/z³)` of a curve `y² = x³ + b`; `z = 0` is the point at infinity. The plain curve
has `b = 4` and the twisted one `b = 4(1 + u)`, but adding points does not involve `b`. -/
structure Point where
  x : Fp2
  y : Fp2
  z : Fp2
  deriving Inhabited

namespace Point
def infinity : Point := ⟨Fp2.one, Fp2.one, Fp2.zero⟩
def isInfinity (a : Point) : Bool := a.z.isZero
def neg (a : Point) : Point := ⟨a.x, a.y.neg, a.z⟩

def double (a : Point) : Point :=
  let xx := a.x.sqr
  let yy := a.y.sqr
  let yyyy := yy.sqr
  let d := ((((a.x.add yy).sqr).sub xx).sub yyyy).twice
  let e := xx.thrice
  let x := (e.sqr.sub d).sub d
  ⟨x, (e.mul (d.sub x)).sub yyyy.twice.twice.twice, (a.y.mul a.z).twice⟩

def add (a b : Point) : Point :=
  if a.isInfinity then b
  else if b.isInfinity then a
  else
    let za := a.z.sqr
    let zb := b.z.sqr
    let ua := a.x.mul zb
    let sa := (a.y.mul b.z).mul zb
    let h := (b.x.mul za).sub ua
    let r := ((b.y.mul a.z).mul za).sub sa
    if h.isZero then
      if r.isZero then a.double else infinity
    else
      let hh := h.sqr
      let hhh := h.mul hh
      let v := ua.mul hh
      let x := ((r.sqr.sub hhh).sub v).sub v
      ⟨x, (r.mul (v.sub x)).sub (sa.mul hhh), (a.z.mul b.z).mul h⟩

/-- `k` times the point (`k` an ordinary number, in words). -/
def scale (a : Point) (k : Array UInt64) : Point := Id.run do
  let mut r := infinity
  for h : w in [0:k.size] do
    have : w < k.size := h.upper
    have : k.size - 1 - w < k.size := by omega
    let word := k[k.size - 1 - w]
    for b in [0:64] do
      r := r.double
      if (word >>> (63 - b).toUInt64) &&& 1 == 1 then
        r := r.add a
  return r

/-- The same point with `z = 1`. -/
def affine (a : Point) : Point :=
  if a.isInfinity || a.z.same Fp2.one then a
  else
    let zi := a.z.inv
    ⟨a.x.mul zi.sqr, (a.y.mul zi.sqr).mul zi, Fp2.one⟩

def same (a b : Point) : Bool :=
  if a.isInfinity || b.isInfinity then a.isInfinity && b.isInfinity
  else
    let za := a.z.sqr
    let zb := b.z.sqr
    (a.x.mul zb).same (b.x.mul za) && ((a.y.mul zb).mul b.z).same ((b.y.mul za).mul a.z)

/-- `affine` of each point (none the point at infinity), with one inversion for all of them: the inverse of
each `z` is the inverse of the product of all, times the product of the others. -/
def affineAll (pts : Array Point) : Array Point := Id.run do
  -- the product of the `z` before each point (those that are not 1 already)
  let mut before : Array Fp2 := Array.emptyWithCapacity pts.size
  let mut all := Fp2.one
  for q in pts do
    before := before.push all
    if !q.z.same Fp2.one then
      all := all.mul q.z
  -- from the last point back: the inverse of the product of the `z` up to and including it
  let mut inverse := all.inv
  let mut out := pts
  for hj : j in [0:pts.size] do
    have : j < pts.size := hj.upper
    let k := pts.size - 1 - j
    let q := pts[pts.size - 1 - j]'(by omega)
    if !q.z.same Fp2.one then
      if hb : k < before.size then
        let zi := inverse.mul before[k]
        inverse := inverse.mul q.z
        if ho : k < out.size then
          let zz := zi.sqr
          out := out.set k ⟨q.x.mul zz, (q.y.mul zz).mul zi, Fp2.one⟩ ho
  return out

/-- The curve's parameter is minus this; its bits steer the pairing. -/
def parameter : UInt64 := 0xd201000000010000

/-- The point times the curve's parameter. -/
def timesParameter (a : Point) : Point := (a.scale #[parameter]).neg

def psiX : Fp2 := (gammas[2]'(by omega)).inv
def psiY : Fp2 := (gammas[3]'(by omega)).inv

/-- A map of the twisted curve to itself that multiplies the points of the group by `p`. -/
def psi (a : Point) : Point := ⟨a.x.conj.mul psiX, a.y.conj.mul psiY, a.z.conj⟩

/-- Is a point of the twisted curve in the group signatures live in (the points of order r)? There
`psi` is multiplication by the parameter, and only there. -/
def inGroup (a : Point) : Bool := a.psi.same a.timesParameter

/-- A point from its compressed form: its `x`, most significant byte first, in 48 bytes for the plain
curve and 96 for the twisted one (second half first), with three flags on top: compressed, infinity,
and which `y`. A point of the twisted curve must be in the group. -/
def ofBytes (b : ByteArray) : Option Point := Id.run do
  let twisted := b.size == 96
  let flags := Fast.byte b 0
  if (b.size != 48 && !twisted) || flags &&& 0x80 == 0 then
    return none
  if flags &&& 0x40 != 0 then
    return some infinity
  let first := coordinate b 0
  let second := if twisted then coordinate b 48 else Bls12381.zero
  if atLeast first p || atLeast second p then
    return none
  let x : Fp2 := if twisted then ⟨enter second, enter first⟩ else ⟨enter first, Bls12381.zero⟩
  let four := small 4
  match ((x.sqr.mul x).add ⟨four, if twisted then four else Bls12381.zero⟩).sqrt with
  | none => return none
  | some y =>
    let point : Point := ⟨x, if y.larger != (flags &&& 0x20 != 0) then y.neg else y, Fp2.one⟩
    if (twisted && !point.inGroup) || (!twisted && !Bls12381.isZero y.b) then
      return none
    return some point

/-- The compressed form. -/
def toBytes (a : Point) (twisted : Bool) : ByteArray :=
  if a.isInfinity then Fast.pushZeros (ByteArray.empty.push 0xC0) (if twisted then 95 else 47)
  else
    let q := a.affine
    let b := if twisted then bytesOf q.x.b ++ bytesOf q.x.a else bytesOf q.x.a
    if h : b.size > 0 then b.set 0 (b[0]'(by omega) ||| (if q.y.larger then 0xA0 else 0x80)) else b
/-- A point of the twisted curve written in full, 192 bytes: x, then y, each most significant byte
first and second half first, with the flag for the point at infinity on top. It must be on the curve
and in the group. -/
def ofWide (b : ByteArray) : Option Point := Id.run do
  let flags := Fast.byte b 0
  if b.size != 192 || flags &&& 0xA0 != 0 then
    return none
  if flags &&& 0x40 != 0 then
    return some infinity
  let x1 := coordinate b 0
  let x0 := coordinate b 48
  let y1 := coordinate b 96
  let y0 := coordinate b 144
  if atLeast x1 p || atLeast x0 p || atLeast y1 p || atLeast y0 p then
    return none
  let x : Fp2 := ⟨enter x0, enter x1⟩
  let y : Fp2 := ⟨enter y0, enter y1⟩
  let four := small 4
  let point : Point := ⟨x, y, Fp2.one⟩
  return if y.sqr.same ((x.sqr.mul x).add ⟨four, four⟩) && point.inGroup then some point else none

def toWide (a : Point) : ByteArray :=
  if a.isInfinity then Fast.pushZeros ((ByteArray.emptyWithCapacity 192).push 0x40) 191
  else
    let q := a.affine
    bytesOf q.x.b ++ bytesOf q.x.a ++ bytesOf q.y.b ++ bytesOf q.y.a

end Point

/-- A point of the plain curve over the numbers themselves: `Point` holds it over pairs whose second halves
are zero, which costs three times the work. The same coordinates, `(x/z², y/z³)`, and the same steps, so
the same numbers come out: for adding up many keys. -/
structure G1 where
  x : Fp
  y : Fp
  z : Fp
  deriving Inhabited

namespace G1
def infinity : G1 := ⟨one, one, zero⟩
def isInfinity (a : G1) : Bool := Bls12381.isZero a.z
/-- A point of the plain curve (the second halves of its coordinates are zero). -/
def ofPoint (a : Point) : G1 := ⟨a.x.a, a.y.a, a.z.a⟩
def toPoint (a : G1) : Point := ⟨⟨a.x, zero⟩, ⟨a.y, zero⟩, ⟨a.z, zero⟩⟩
def neg (a : G1) : G1 := ⟨a.x, fneg a.y, a.z⟩

/-- `Point.double`. -/
def double (a : G1) : G1 :=
  let xx := fmul a.x a.x
  let yy := fmul a.y a.y
  let yyyy := fmul yy yy
  let s := fadd a.x yy
  let d1 := fsub (fsub (fmul s s) xx) yyyy
  let d := fadd d1 d1
  let e := fadd (fadd xx xx) xx
  let x := fsub (fsub (fmul e e) d) d
  let y2 := fadd yyyy yyyy
  let y4 := fadd y2 y2
  let yz := fmul a.y a.z
  ⟨x, fsub (fmul e (fsub d x)) (fadd y4 y4), fadd yz yz⟩

/-- `Point.add`. Where `b` has `z = 1` (a key as read), the products by 1 are left out. -/
def add (a b : G1) : G1 :=
  if a.isInfinity then b
  else if b.isInfinity then a
  else
    let za := fmul a.z a.z
    let unit := same b.z one
    let ua := if unit then a.x else fmul a.x (fmul b.z b.z)
    let sa := if unit then a.y else fmul (fmul a.y b.z) (fmul b.z b.z)
    let h := fsub (fmul b.x za) ua
    let r := fsub (fmul (fmul b.y a.z) za) sa
    if isZero h then
      if isZero r then a.double else infinity
    else
      let hh := fmul h h
      let hhh := fmul h hh
      let v := fmul ua hh
      let x := fsub (fsub (fsub (fmul r r) hhh) v) v
      ⟨x, fsub (fmul r (fsub v x)) (fmul sa hhh), fmul (if unit then a.z else fmul a.z b.z) h⟩
end G1

/-- The order of both groups: a point of either, times this, is nothing. Four words, least significant first. -/
def orderWords : Vector UInt64 4 := #v[0xffffffff00000001, 0x53bda402fffe5bfe, 0x3339d80809a1d805, 0x73eda753299d7d48]
def order : Array UInt64 := orderWords.toArray

/-- The number written in `bytes`, most significant first, modulo the groups' order: four words, least significant first. -/
def scalarOf (bytes : ByteArray) : Array UInt64 := Id.run do
  let n := orderWords
  let mut a : Vector UInt64 4 := Vector.replicate 4 0
  for h : i in [0:8 * bytes.size] do
    have : i < 8 * bytes.size := h.upper
    have : i / 8 < bytes.size := by omega
    -- twice it, plus the next bit; less the order if it has reached it (it stays below twice the order, which fits)
    let bit := ((bytes[i / 8] >>> (7 - i % 8).toUInt8) &&& 1).toUInt64
    let a0 := a[0]'(by omega)
    let a1 := a[1]'(by omega)
    let a2 := a[2]'(by omega)
    a := #v[(a0 <<< 1) ||| bit, (a1 <<< 1) ||| (a0 >>> 63), (a2 <<< 1) ||| (a1 >>> 63), (a[3]'(by omega) <<< 1) ||| (a2 >>> 63)]
    let mut reached := true
    for k in [0:4] do
      let j := 3 - k
      have : j < 4 := by omega
      if a[j] != n[j] then
        reached := a[j] > n[j]
        break
    if reached then
      let mut borrow : UInt64 := 0
      let mut out := a
      for h : k in [0:4] do
        have : k < 4 := h.upper
        out := out.set k (a[k] - n[k] - borrow)
        borrow := if a[k] < n[k] || (a[k] == n[k] && borrow == 1) then 1 else 0
      a := out
  return a.toArray

/-- The generator of the plain curve's group. -/
def generator : Point :=
  match Point.ofBytes (Hex.decode "97f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb") with
  | some g => g
  | none => Point.infinity

-- ------------------------------------------------- a message's point (RFC 9380)

/-- 256 bytes spun out of a message with SHA-256, for the purpose `domain` names. -/
def expand (message domain : ByteArray) : ByteArray := Id.run do
  let tag := domain.push domain.size.toUInt8
  let first := Sha256.hash ((((Fast.zeroed 64 (128 + message.size) ++ message).push 1).push 0).push 0 ++ tag)
  let mut block := Sha256.hash ((first.push 1) ++ tag)
  let mut out := block
  for i in [2:9] do
    let mut mixed := ByteArray.emptyWithCapacity 80
    for k in [0:4] do
      mixed := Fast.push64 mixed (Fast.le64 first (8 * k) ^^^ Fast.le64 block (8 * k))
    block := Sha256.hash ((mixed.push i.toUInt8) ++ tag)
    out := out ++ block
  return out

/-- The 64 bytes at `o` as a number modulo p. -/
def reduced (b : ByteArray) (o : Nat) : Fp :=
  fadd (fmul (enter (number b o)) (enter #v[0, 0, 0, 0, 1, 0])) (enter (number b (o + 32)))

/-- A polynomial at `x`: coefficients from the constant up. -/
def polynomial (coefficients : Array Fp2) (x : Fp2) : Fp2 := Id.run do
  let mut r := Fp2.zero
  for h : k in [0:coefficients.size] do
    have : k < coefficients.size := h.upper
    have : coefficients.size - 1 - k < coefficients.size := by omega
    r := (r.mul x).add coefficients[coefficients.size - 1 - k]
  return r

/-- `−b/a` of the curve `mapToCurve` maps to first. -/
def minusBOverA : Fp2 := (Fp2.neg ⟨small 1012, small 1012⟩).mul (Fp2.inv ⟨zero, small 240⟩)

/-- A point of the twisted curve from a pair of numbers. The simplified SWU map finds a point of
another curve, `y² = x³ + 240u·x + 1012(1 + u)`, and a map of degree three (whose coefficients are small
fractions; the nines and twenty-sevens under them go into `z`) carries it to the twisted curve. -/
def mapToCurve (t : Fp2) : Point := Id.run do
  let a : Fp2 := ⟨zero, small 240⟩
  let b : Fp2 := ⟨small 1012, small 1012⟩
  let z : Fp2 := ⟨minus 2, minus 1⟩
  let zt := z.mul t.sqr
  let v := zt.sqr.add zt
  let mut x := if v.isZero then b.mul (z.mul a).inv else minusBOverA.mul (Fp2.one.add v.inv)
  -- `x` if `x³ + a·x + b` has a root, or else `z·t²·x`, which then has one
  let mut root := Fp2.zero
  match (((x.sqr.add a).mul x).add b).sqrt with
  | some r => root := r
  | none =>
    x := zt.mul x
    match (((x.sqr.add a).mul x).add b).sqrt with
    | some r => root := r
    | none => root := Fp2.zero
  -- of the two roots, the one as odd as `t`
  let y := if root.odd != t.odd then root.neg else root
  let xn := polynomial #[⟨small 304, small 304⟩, ⟨zero, minus 24⟩, ⟨small 12, minus 12⟩, Fp2.one] x
  let xd := polynomial #[⟨zero, minus 72⟩, ⟨small 12, minus 12⟩, Fp2.one] x
  let yn := polynomial #[⟨small 752, small 752⟩, ⟨zero, small 264⟩, ⟨minus 18, small 18⟩, Fp2.one.neg] x
  let yd := polynomial #[⟨minus 432, minus 432⟩, ⟨zero, minus 216⟩, ⟨small 18, minus 18⟩, Fp2.one] x
  return ⟨(xn.mul xd).mul yd.sqr, ((y.mul yn).mul (xd.sqr.mul xd)).mul yd.sqr, (xd.mul yd).scale (small 3)⟩

/-- The point of the group that stands for a message, for the purpose `domain` names. -/
def hashToCurve (message domain : ByteArray) : Point :=
  let bytes := expand message domain
  let q := (mapToCurve ⟨reduced bytes 0, reduced bytes 64⟩).add (mapToCurve ⟨reduced bytes 128, reduced bytes 192⟩)
  -- into the group: (x² − x − 1)·q + (x − 1)·psi(q) + psi(psi(2q)), x the parameter
  let a := q.timesParameter
  let b := q.psi
  let c := (a.add b).timesParameter
  ((((q.double.psi.psi.add b.neg).add c).add a.neg).add q.neg)

-- ------------------------------------------------- twelve numbers: polynomials in w over pairs, w⁶ = 1 + u

/-- Six coefficients, of 1 to w⁵. -/
abbrev Fp12 := Vector Fp2 6

def one12 : Fp12 := #v[Fp2.one, Fp2.zero, Fp2.zero, Fp2.zero, Fp2.zero, Fp2.zero]

/-- The even or the odd half of a twelve-fold number: `c0 + c1·v + c2·v²` with `v = w²` (so `v³ = 1 + u`), the
coefficients of 1, w², w⁴ or of w, w³, w⁵. Two halves multiply as numbers of degree two (Karatsuba: six
products of pairs), and two twelve-fold numbers as numbers of degree one in `w` over them (three of those). -/
structure Fp6 where
  c0 : Fp2
  c1 : Fp2
  c2 : Fp2
  deriving Inhabited

namespace Fp6
def add (x y : Fp6) : Fp6 := ⟨x.c0.add y.c0, x.c1.add y.c1, x.c2.add y.c2⟩
def sub (x y : Fp6) : Fp6 := ⟨x.c0.sub y.c0, x.c1.sub y.c1, x.c2.sub y.c2⟩
/-- Times `v`. -/
def timesV (x : Fp6) : Fp6 := ⟨x.c2.timesXi, x.c0, x.c1⟩
def mul (x y : Fp6) : Fp6 :=
  let t0 := x.c0.mul y.c0
  let t1 := x.c1.mul y.c1
  let t2 := x.c2.mul y.c2
  ⟨t0.add ((((x.c1.add x.c2).mul (y.c1.add y.c2)).sub t1).sub t2).timesXi,
    ((((x.c0.add x.c1).mul (y.c0.add y.c1)).sub t0).sub t1).add t2.timesXi,
    ((((x.c0.add x.c2).mul (y.c0.add y.c2)).sub t0).sub t2).add t1⟩
/-- Times `d0 + d1·v`: five products. -/
def mul01 (x : Fp6) (d0 d1 : Fp2) : Fp6 :=
  let t0 := x.c0.mul d0
  let t1 := x.c1.mul d1
  ⟨t0.add (x.c2.mul d1).timesXi, (((x.c0.add x.c1).mul (d0.add d1)).sub t0).sub t1, (x.c2.mul d0).add t1⟩
/-- Times `d·v`: three products. -/
def mul1 (x : Fp6) (d : Fp2) : Fp6 := ⟨(x.c2.mul d).timesXi, x.c0.mul d, x.c1.mul d⟩
end Fp6

def evens (x : Fp12) : Fp6 := ⟨x[0]'(by omega), x[2]'(by omega), x[4]'(by omega)⟩
def odds (x : Fp12) : Fp6 := ⟨x[1]'(by omega), x[3]'(by omega), x[5]'(by omega)⟩
def join (e o : Fp6) : Fp12 := #v[e.c0, o.c0, e.c1, o.c1, e.c2, o.c2]

/-- `(a + b·w)(c + d·w) = (ac + v·bd) + ((a + b)(c + d) − ac − bd)·w`: eighteen products of pairs. -/
def mul12 (x y : Fp12) : Fp12 :=
  let a := evens x
  let b := odds x
  let c := evens y
  let d := odds y
  let t0 := a.mul c
  let t1 := b.mul d
  join (t0.add t1.timesV) ((((a.add b).mul (c.add d)).sub t0).sub t1)

/-- `(a + b·w)² = ((a + b)(a + v·b) − ab − v·ab) + 2ab·w`: twelve products of pairs. -/
def sqr12 (x : Fp12) : Fp12 :=
  let a := evens x
  let b := odds x
  let t := a.mul b
  join ((((a.add b).mul (a.add b.timesV)).sub t).sub t.timesV) (t.add t)

/-- The power `p⁶`, which for the numbers a pairing ends in is the inverse. -/
def conj12 (x : Fp12) : Fp12 :=
  #v[x[0]'(by omega), (x[1]'(by omega)).neg, x[2]'(by omega), (x[3]'(by omega)).neg, x[4]'(by omega), (x[5]'(by omega)).neg]

/-- The power `p`. -/
def frobenius (x : Fp12) : Fp12 := Id.run do
  let mut out := x
  for h : i in [0:6] do
    have : i < 6 := h.upper
    out := out.set i (out[i].conj.mul gammas[i])
  return out

/-- The inverse: `x` times its conjugate has only even powers of `w`, and such a number times its
powers `p²` and `p⁴` is a pair. -/
def inv12 (x : Fp12) : Fp12 := Id.run do
  let n := mul12 x (conj12 x)
  let n2 := frobenius (frobenius n)
  let rest := mul12 n2 (frobenius (frobenius n2))
  let norm := ((mul12 n rest)[0]'(by omega)).inv
  let mut out := mul12 (conj12 x) rest
  for h : i in [0:6] do
    have : i < 6 := h.upper
    out := out.set i (out[i].mul norm)
  return out

def isOne12 (x : Fp12) : Bool := Id.run do
  for h : i in [1:6] do
    have : i < 6 := h.upper
    if !x[i].isZero then
      return false
  return (x[0]'(by omega)).same Fp2.one

-- ------------------------------------------------- the pairing

-- A point (x', y') of the twisted curve stands for the point (x'/w², y'/w³) of the plain curve over
-- the twelve-fold field. A line through two such points, taken at a plain point (x, y) and multiplied
-- by w³, is `(slope·x' − y') − slope·x·w² + y·w³`: three coefficients. Factors that lie in a smaller
-- field (w³ here, denominators below) do not matter: the final power sends them to one.

def line (c0 c2 c3 : Fp2) : Fp12 := #v[c0, Fp2.zero, c2, c3, Fp2.zero, Fp2.zero]

/-- The tangent at `t`, taken at `(x, y)`, and twice `t` (`Point.double`): the squares they share are
worked out once. -/
def tangentDouble (t : Point) (x y : Fp) : Fp12 × Point :=
  let xx := t.x.sqr
  let yy := t.y.sqr
  let yyyy := yy.sqr
  let e := xx.thrice
  let zz := t.z.sqr
  let yz := (t.y.mul t.z).twice
  let d := ((((t.x.add yy).sqr).sub xx).sub yyyy).twice
  let x2 := (e.sqr.sub d).sub d
  (line ((t.x.mul e).sub yy.twice) ((e.mul zz).scale x).neg ((yz.mul zz).scale y),
    ⟨x2, (e.mul (d.sub x2)).sub yyyy.twice.twice.twice, yz⟩)

/-- `f` times a line, whose coefficients of w, w⁴ and w⁵ are zero: as `mul12`, with the halves of the line
`c0 + c2·v` and `c3·v` (thirteen products of pairs). -/
def mulLine (f l : Fp12) : Fp12 :=
  let c0 := l[0]'(by omega)
  let c2 := l[2]'(by omega)
  let c3 := l[3]'(by omega)
  let a := evens f
  let b := odds f
  let t0 := a.mul01 c0 c2
  let t1 := b.mul1 c3
  join (t0.add t1.timesV) ((((a.add b).mul01 c0 (c2.add c3)).sub t0).sub t1)

/-- The line through `t` and `q` (which has `z = 1`), taken at `(x, y)`. -/
def chord (t q : Point) (x y : Fp) : Fp12 :=
  let zz := t.z.sqr
  let r := ((q.y.mul zz).mul t.z).sub t.y
  let zh := t.z.mul ((q.x.mul zz).sub t.x)
  line ((r.mul q.x).sub (zh.mul q.y)) (r.scale x).neg (zh.scale y)

/-- Miller's loop for several pairs at once: plain points and twisted points, all with `z = 1`. -/
def miller (plain twisted : Array Point) : Fp12 := Id.run do
  if h : plain.size ≤ twisted.size then
    let mut f := one12
    let mut ts : Vector Point twisted.size := ⟨twisted, rfl⟩
    let mut i := 63
    while i > 0 do
      i := i - 1
      f := sqr12 f
      for hk : k in [0:plain.size] do
        have : k < plain.size := hk.upper
        have : k < twisted.size := by omega
        let (l, t2) := tangentDouble ts[k] plain[k].x.a plain[k].y.a
        f := mulLine f l
        ts := ts.set k t2
      if (Point.parameter >>> i.toUInt64) &&& 1 == 1 then
        for hk : k in [0:plain.size] do
          have : k < plain.size := hk.upper
          have : k < twisted.size := by omega
          f := mulLine f (chord ts[k] twisted[k] plain[k].x.a plain[k].y.a)
          ts := ts.set k (ts[k].add twisted[k])
    return f
  else
    return one12

/-- The square of `a + b·s`, where `s = w³` (so `s²` is `1 + u`): its two halves. -/
def sqr4 (a b : Fp2) : Fp2 × Fp2 :=
  let aa := a.sqr
  let bb := b.sqr
  (aa.add bb.timesXi, (((a.add b).sqr).sub aa).sub bb)

/-- The square of a number whose conjugate is its inverse, as the numbers a pairing ends in are
(Granger and Scott): written `a + b·w + c·w²` with `a`, `b`, `c` of the form above, it is
`(3a² − 2ā) + (3s·c² + 2b̄)·w + (3b² − 2c̄)·w²`, the bar changing the sign of `s`. -/
def sqrUnitary (x : Fp12) : Fp12 :=
  let x0 := x[0]'(by omega)
  let x1 := x[1]'(by omega)
  let x2 := x[2]'(by omega)
  let x3 := x[3]'(by omega)
  let x4 := x[4]'(by omega)
  let x5 := x[5]'(by omega)
  let (a0, a1) := sqr4 x0 x3
  let (b0, b1) := sqr4 x1 x4
  let (c0, c1) := sqr4 x2 x5
  -- (3a − 2x as 2(a − x) + a, and 3a + 2x as 2(a + x) + a: one addition fewer)
  let c1x := c1.timesXi
  #v[(a0.sub x0).twice.add a0, (c1x.add x1).twice.add c1x, (b0.sub x2).twice.add b0,
    (a1.add x3).twice.add a1, (c0.sub x4).twice.add c0, (b1.add x5).twice.add b1]

/-- The power minus the parameter, of a number whose conjugate is its inverse. -/
def powParameter (x : Fp12) : Fp12 := Id.run do
  let mut r := x
  let mut i := 63
  while i > 0 do
    i := i - 1
    r := sqrUnitary r
    if (Point.parameter >>> i.toUInt64) &&& 1 == 1 then
      r := mul12 r x
  return conj12 r

/-- The power `3(p¹² − 1)/r`, which is one exactly when the power `(p¹² − 1)/r` is. With x the
parameter, `3(p⁴ − p² + 1)/r = (x − 1)²(x + p)(x² + p² − 1) + 3`. -/
def finalPower (f : Fp12) : Fp12 :=
  let g0 := mul12 (conj12 f) (inv12 f)
  let g := mul12 (frobenius (frobenius g0)) g0
  let t := mul12 (powParameter g) (conj12 g)
  let a := mul12 (powParameter t) (conj12 t)
  let b := mul12 (powParameter a) (frobenius a)
  let c := mul12 (mul12 (powParameter (powParameter b)) (frobenius (frobenius b))) (conj12 b)
  mul12 c (mul12 (sqrUnitary g) g)

/-- Do the pairings of each plain point with its twisted point multiply to one? None may be the point at infinity. -/
def pairingsCancel (plain twisted : Array Point) : Bool := Id.run do
  if h : plain.size ≤ twisted.size then
    let mut ps : Array Point := Array.emptyWithCapacity plain.size
    let mut qs : Array Point := Array.emptyWithCapacity plain.size
    for hk : k in [0:plain.size] do
      have : k < plain.size := hk.upper
      have : k < twisted.size := by omega
      if plain[k].isInfinity || twisted[k].isInfinity then
        return false
      ps := ps.push plain[k]
      qs := qs.push twisted[k]
    return isOne12 (finalPower (miller (Point.affineAll ps) (Point.affineAll qs)))
  else
    return false

/-- Is `signature` the signature of `message` by `key` (or the sum of signatures by the keys that sum to `key`)? -/
def verify (key : Point) (message domain : ByteArray) (signature : Point) : Bool :=
  pairingsCancel #[key, generator.neg] #[hashToCurve message domain, signature]

end Bls12381
