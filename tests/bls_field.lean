import Crypto.Bls12381

/-! The numbers modulo p under BLS12-381, on the ones at the edges (0, 1, 2, p − 2, p − 1, p, p + 1, 2p − 1,
2^381 − 1, 2^384 − 1, single bits across the six words and their complements) and on random ones, alone and
fed back into one another: `fadd`, `fsub`, `fneg`, `subRaw` and `fmul`, and what is built on them (pairs,
powers, inverses, square roots). tests/expected/bls_field.txt was written by the arithmetic as it was
before it was written out word by word: any way of doing it must give the same bytes, for numbers below p
and (where an operation takes them) above it. -/

open Bls12381

/-- The six words, most significant first, as hex. -/
def hexOf (a : Fp) : String := Id.run do
  let mut out := ByteArray.emptyWithCapacity 48
  for k in [0:6] do
    have : 5 - k < 6 := by omega
    for j in [0:8] do
      out := out.push (a[5 - k] >>> (8 * (7 - j)).toUInt64).toUInt8
  return Hex.encode out

def bytesOfWords (a : Fp) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 48
  for h : k in [0:6] do
    have : k < 6 := h.upper
    for j in [0:8] do
      out := out.push (a[k] >>> (8 * j).toUInt64).toUInt8
  return out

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
  let mut out : Array Fp := #[zero, one1, two, subRaw p two, subRaw p one1, p, #v[0xb9feffffffffaaac, 0x1eabfffeb153ffff, 0x6730d2a0f6b0f624, 0x64774b84f38512bf, 0x4b1ba7b6434bacd7, 0x1a0111ea397fe69a],
    #v[0x73fdffffffff5555, 0x3d57fffd62a7ffff, 0xce61a541ed61ec48, 0xc8ee9709e70a257e, 0x96374f6c869759ae, 0x340223d472ffcd34],
    #v[ones, ones, ones, ones, ones, 0x1fffffffffffffff], #v[ones, ones, ones, ones, ones, ones], one, small 2, minus 1, minus 2]
  for i in [0:381] do
    if i % 37 == 0 || i % 64 == 63 || i % 64 == 0 then
      out := out.push (bitOf i false)
      out := out.push (bitOf i true)
  return out

/-- Everything of `a` and `b`, appended to `acc`. -/
def ops (acc : ByteArray) (a b : Fp) : ByteArray :=
  let s := fadd a b
  let d := fsub a b
  let m := fmul a b
  acc ++ bytesOfWords s ++ bytesOfWords d ++ bytesOfWords m ++ bytesOfWords (fneg b) ++ bytesOfWords (subRaw a b)
    ++ bytesOfWords (fmul s d) ++ bytesOfWords (fsub (fmul s s) (fmul d d)) ++ bytesOfWords (fadd m (fneg m))
    ++ bytesOfWords (fadd (fadd s d) (fsub d s))

/-- Below p: a pair of them, its powers and roots. -/
def heavy (acc : ByteArray) (a b : Fp) : ByteArray :=
  let x : Fp2 := ⟨a, b⟩
  let y : Fp2 := ⟨fmul a a, fsub b a⟩
  let root := match (x.mul x).sqrt with
    | some r => bytesOfWords r.a ++ bytesOfWords r.b
    | none => ByteArray.empty.push 0
  acc ++ bytesOfWords (finv a) ++ bytesOfWords (fsqrt b) ++ bytesOfWords (x.mul y).a ++ bytesOfWords (x.mul y).b
    ++ bytesOfWords x.sqr.a ++ bytesOfWords x.sqr.b ++ bytesOfWords x.inv.a ++ bytesOfWords x.timesXi.b ++ root

def main : IO Unit := do
  let es := edges
  let mut acc := ByteArray.empty
  let mut powers := ByteArray.empty
  for a in es do
    for b in es do
      acc := ops acc a b
    IO.println s!"{hexOf a}: neg {hexOf (fneg a)}, square {hexOf (fmul a a)}, in and out {hexOf (leave (enter a))}"
  IO.println s!"edge pairs ({es.size} numbers): {Hex.encode (Sha256.hash acc)}"
  -- below p: the edges that are, as numbers and in Montgomery form
  for a in es do
    if !(atLeast a p) then
      powers := heavy powers a (enter a)
  IO.println s!"edge powers: {Hex.encode (Sha256.hash powers)}"
  -- random numbers below p, and a long chain
  let mut r := Sha256.hash "field".toUTF8
  let mut rand := ByteArray.empty
  let mut rough := ByteArray.empty
  let mut x := one
  for i in [0:400] do
    r := Sha256.hash r
    let r2 := Sha256.hash r
    let w : Fp := #v[Fast.le64 r 0, Fast.le64 r 8, Fast.le64 r 16, Fast.le64 r 24, Fast.le64 r2 0, Fast.le64 r2 8 &&& 0x1fffffffffffffff]
    let v : Fp := #v[Fast.le64 r2 16, Fast.le64 r2 24, Fast.le64 r 0 ^^^ Fast.le64 r2 0, Fast.le64 r 8, Fast.le64 r 16, Fast.le64 r 24 &&& 0x0fffffffffffffff]
    -- (all 381 bits: some above p)
    rough := ops rough w v
    let a := if atLeast w p then subRaw w p else w
    let b := if atLeast v p then subRaw v p else v
    rand := ops rand a b
    if i % 25 == 0 then
      rand := heavy rand a b
    x := fadd (fmul x a) (fsub (fmul x x) b)
  IO.println s!"random below p: {Hex.encode (Sha256.hash rand)}"
  IO.println s!"random below 2^381: {Hex.encode (Sha256.hash rough)}"
  IO.println s!"chain: {hexOf x}"
