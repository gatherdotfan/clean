import Crypto.Bls12381

/-! The steps of the BLS12-381 pairing, on numbers and points made from a hash: products and squares in
the twelve-fold field (`mul12`, `sqr12`, `sqrUnitary`, `inv12`, `frobenius`, `finalPower`), Miller's loop
on one, two and three pairs, the pairing's verdict on pairs that cancel and pairs that do not, square
roots of pairs (`Fp2.sqrt`), points made affine, and `mapToCurve` and `hashToCurve`. Every result is
printed or digested: tests/expected/bls_pairing.txt was written by the code before the twelve-fold
products were split into halves and the keys added up on the plain curve's own numbers, and any way of
working them out must give the same bytes. -/

open Bls12381

def wordsOf (a : Fp) : ByteArray := bytesOf a

def pairBytes (x : Fp2) : ByteArray := wordsOf x.a ++ wordsOf x.b

def twelveBytes (x : Fp12) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for h : i in [0:6] do
    have : i < 6 := h.upper
    out := out ++ pairBytes x[i]
  return out

/-- A number below p from 64 bytes of hash. -/
def numberOf (seed : ByteArray) : Fp := reduced (Sha256.hash seed ++ Sha256.hash (seed.push 1)) 0

def pairOf (seed : ByteArray) : Fp2 := ⟨numberOf seed, numberOf (seed.push 2)⟩

def twelveOf (seed : ByteArray) : Fp12 :=
  #v[pairOf (seed.push 10), pairOf (seed.push 11), pairOf (seed.push 12), pairOf (seed.push 13), pairOf (seed.push 14),
    pairOf (seed.push 15)]

def pointBytes (p : Point) : ByteArray := pairBytes p.x ++ pairBytes p.y ++ pairBytes p.z

def main : IO Unit := do
  -- the twelve-fold field
  let mut acc := ByteArray.empty
  for i in [0:40] do
    let seed := "twelve".toUTF8.push i.toUInt8
    let x := twelveOf seed
    let y := twelveOf (seed.push 1)
    -- a number with zeros where a line has them, and one with only some coefficients
    let l : Fp12 := #v[pairOf (seed.push 3), Fp2.zero, pairOf (seed.push 4), pairOf (seed.push 5), Fp2.zero, Fp2.zero]
    let thin : Fp12 := #v[Fp2.zero, pairOf (seed.push 6), Fp2.zero, Fp2.zero, Fp2.one, Fp2.zero]
    acc := acc ++ twelveBytes (mul12 x y) ++ twelveBytes (mul12 y x) ++ twelveBytes (sqr12 x) ++ twelveBytes (mul12 x l)
      ++ twelveBytes (mul12 l x) ++ twelveBytes (mul12 x thin) ++ twelveBytes (sqr12 l) ++ twelveBytes (frobenius x)
    if i % 8 == 0 then
      let u := mul12 (conj12 x) (inv12 x)
      let unitary := mul12 (frobenius (frobenius u)) u
      acc := acc ++ twelveBytes (inv12 x) ++ twelveBytes unitary ++ twelveBytes (sqrUnitary unitary)
        ++ twelveBytes (sqr12 unitary) ++ twelveBytes (powParameter unitary) ++ twelveBytes (finalPower x)
  IO.println s!"twelve-fold products: {Hex.encode (Sha256.hash acc)}"
  IO.println s!"edges: {Hex.encode (Sha256.hash (twelveBytes (mul12 one12 one12) ++ twelveBytes (sqr12 one12) ++ twelveBytes (mul12 (twelveOf ByteArray.empty) one12) ++ twelveBytes (sqr12 #v[Fp2.zero, Fp2.zero, Fp2.zero, Fp2.zero, Fp2.zero, Fp2.zero])))}"

  -- points: multiples of the generators, and messages' points
  let g2 := hashToCurve "a twisted generator".toUTF8 "test".toUTF8
  let mut pts := ByteArray.empty
  let mut plain : Array Point := Array.emptyWithCapacity 4
  let mut twisted : Array Point := Array.emptyWithCapacity 4
  for k in [0:4] do
    let a := generator.scale #[0x1234567 * (k.toUInt64 + 1) + 77]
    let b := g2.scale #[0x7654321 * (k.toUInt64 + 3) + 5]
    plain := plain.push a
    twisted := twisted.push b
    pts := pts ++ pointBytes a ++ pointBytes b ++ pointBytes a.affine ++ pointBytes b.affine ++ pointBytes (a.add a.double).affine
      ++ pointBytes (b.add b.double).affine
  IO.println s!"points: {Hex.encode (Sha256.hash pts)}"
  let mut affine : Array Point := Array.emptyWithCapacity 4
  let mut affineT : Array Point := Array.emptyWithCapacity 4
  for a in plain do
    affine := affine.push a.affine
  for b in twisted do
    affineT := affineT.push b.affine
  IO.println s!"Miller, one pair: {Hex.encode (Sha256.hash (twelveBytes (miller #[affine[0]!] #[affineT[0]!])))}"
  IO.println s!"Miller, two pairs: {Hex.encode (Sha256.hash (twelveBytes (miller #[affine[0]!, affine[1]!] #[affineT[0]!, affineT[1]!])))}"
  IO.println s!"Miller, three pairs: {Hex.encode (Sha256.hash (twelveBytes (miller #[affine[1]!, affine[2]!, affine[3]!] #[affineT[1]!, affineT[2]!, affineT[3]!])))}"
  IO.println s!"pairing: {Hex.encode (Sha256.hash (twelveBytes (finalPower (miller #[affine[0]!] #[affineT[0]!]))))}"
  -- e(a·G, b·H) e(−ab·G, H) = 1, and not when one factor is off
  let ka : UInt64 := 0x1234567
  let kb : UInt64 := 0x89abcdef
  let aG := generator.scale #[ka]
  let bH := g2.scale #[kb]
  let abG := generator.scale #[ka * kb, Fast.mulHi ka kb]
  IO.println s!"cancel: {pairingsCancel #[aG, abG.neg] #[bH, g2]}; off by one: {pairingsCancel #[aG, abG.neg] #[bH, g2.double]}; jacobian inputs: {pairingsCancel #[aG.double, abG.neg] #[bH, g2.double]}"

  -- square roots of pairs, and the map to the curve
  let mut roots := ByteArray.empty
  let mut found := 0
  for i in [0:60] do
    let x := pairOf ("root".toUTF8.push i.toUInt8)
    let candidates : Array Fp2 := #[x, x.sqr, ⟨x.a, zero⟩, ⟨zero, x.b⟩, ⟨x.a, Fp2.one.a⟩]
    for c in candidates do
      match c.sqrt with
      | some r =>
        found := found + 1
        roots := roots ++ pairBytes r
      | none => roots := roots.push 0
    let q := mapToCurve x
    roots := roots ++ pointBytes q ++ pointBytes q.affine
  IO.println s!"roots ({found} found) and maps: {Hex.encode (Sha256.hash roots)}"
  for text in #["", "abc", "a vote", "another vote"] do
    IO.println s!"point of \"{text}\": {Hex.encode ((hashToCurve text.toUTF8 "BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_".toUTF8).toBytes true)}"
