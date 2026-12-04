import Crypto.Ed25519
import Crypto.Sha256

/-! The field arithmetic under Ed25519, X25519 and Ristretto, on random numbers and on the ones at the edges
(0, 1, p − 1, p, p + 1, 2^255 − 1, numbers whose limbs are all ones, single bits), alone and fed back into
one another so that unreduced results meet every operation. tests/expected/ed25519_field.txt was written
by the ten-limb radix-2^26 arithmetic this file had before the five-limb one: any representation must give
the same bytes. -/

open Ed25519

/-- 32 bytes: `low`, thirty times `fill`, then `top`. -/
def bytes (low fill top : UInt8) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 32
  out := out.push low
  for _ in [0:30] do
    out := out.push fill
  return out.push top

/-- 2^i, or 2^255 − 1 − 2^i when `inverted`. -/
def bit (i : Nat) (inverted : Bool) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 32
  for k in [0:32] do
    let b : UInt8 := if k == i / 8 then (1 : UInt8) <<< (i % 8).toUInt8 else 0
    let all : UInt8 := if k == 31 then 0x7f else 0xff
    out := out.push (if inverted then all ^^^ b else b)
  return out

/-- With p = 2^255 − 19: 0, 1, 2, 19, p − 2, p − 1, p, p + 1, p + 3, 2^255 − 1, 2^256 − 1, 2^255, (p − 1)/2,
(p + 1)/2, and single bits and their complements, spread over the limbs of either representation. -/
def edges : Array ByteArray := Id.run do
  let mut out : Array ByteArray := #[bytes 0 0 0, bytes 1 0 0, bytes 2 0 0, bytes 19 0 0, bytes 0xeb 0xff 0x7f,
    bytes 0xec 0xff 0x7f, bytes 0xed 0xff 0x7f, bytes 0xee 0xff 0x7f, bytes 0xf0 0xff 0x7f, bytes 0xff 0xff 0x7f,
    bytes 0xff 0xff 0xff, bytes 0 0 0x80, bytes 0xf6 0xff 0x3f, bytes 0xf7 0xff 0x3f]
  for i in [0:255] do
    if i % 17 == 0 || i % 51 == 50 || i % 26 == 25 then
      out := out.push (bit i false)
      out := out.push (bit i true)
  return out

/-- Everything the field offers, of `a` and `b`, appended to `acc`. -/
def ops (acc : ByteArray) (a b : Fe) (heavy : Bool) : ByteArray := Id.run do
  let mut out := acc
  let s := Fe.add a b
  let d := Fe.sub a b
  let m := Fe.mul a b
  out := out ++ Fe.toBytes s ++ Fe.toBytes d ++ Fe.toBytes m ++ Fe.toBytes (Fe.sq a) ++ Fe.toBytes (Fe.neg b)
  -- results fed back in before they are reduced
  out := out ++ Fe.toBytes (Fe.mul s d) ++ Fe.toBytes (Fe.sq (Fe.sub d s)) ++ Fe.toBytes (Fe.add m (Fe.neg m))
  out := out ++ Fe.toBytes (Fe.sub (Fe.sq s) (Fe.mul (Fe.add a a) (Fe.add b b)))
  out := out.push (if Fe.isNegative m then 1 else 0)
  out := out.push (if Fe.isZero d then 1 else 0)
  out := out.push (if Fe.eq (Fe.sq d) (Fe.sub (Fe.sq s) (Fe.mul (Fe.add a a) (Fe.add b b))) then 1 else 0)
  if heavy then
    out := out ++ Fe.toBytes (Fe.invert a) ++ Fe.toBytes (Fe.pow22523 b) ++ Fe.toBytes (Fe.mul a (Fe.invert a))
  return out

def main : IO Unit := do
  let mut acc := ByteArray.empty
  let mut heavy := ByteArray.empty
  let es := edges
  -- every pair of edge numbers
  for a in es do
    for b in es do
      acc := ops acc (Fe.fromBytes a) (Fe.fromBytes b) false
    heavy := ops heavy (Fe.fromBytes a) (Fe.fromBytes a) true
    IO.println s!"{Hex.encode a}: {Hex.encode (Fe.toBytes (Fe.fromBytes a))} {Hex.encode (Fe.toBytes (Fe.invert (Fe.fromBytes a)))}"
  IO.println s!"edge pairs ({es.size} numbers): {Hex.encode (Sha256.hash acc)}"
  IO.println s!"edge powers: {Hex.encode (Sha256.hash heavy)}"
  -- random numbers, below 2^255 (the top bit is ignored), and a long chain of products
  let mut r := Sha512.hash "field".toUTF8
  let mut rand := ByteArray.empty
  let mut x := Fe.fromBytes r
  for i in [0:300] do
    r := Sha512.hash r
    let a := Fe.fromBytes (r.extract 0 32)
    let b := Fe.fromBytes (r.extract 32 64)
    rand := ops rand a b (i % 20 == 0)
    x := Fe.add (Fe.mul x a) (Fe.sq (Fe.sub x b))
  IO.println s!"random: {Hex.encode (Sha256.hash rand)}"
  IO.println s!"chain: {Hex.encode (Fe.toBytes x)}"
  -- the curve on top of it
  let mut pts := ByteArray.empty
  for i in [0:40] do
    r := Sha512.hash r
    let seed := r.extract 0 32
    let pk := publicKey seed
    pts := pts ++ pk ++ sign seed pk (r.extract 32 (32 + i))
    pts := pts.push (if Point.isOnCurve (r.extract 0 32) then 1 else 0)
    match Point.decode (r.extract 0 32) with
    | some q => pts := pts ++ Point.encode (Point.dbl q) ++ Point.encode (Point.add q basePoint)
    | none => pts := pts.push 2
  IO.println s!"keys, signatures, points: {Hex.encode (Sha256.hash pts)}"
