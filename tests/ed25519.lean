import Crypto.Ed25519

/-- The twelve cases of "Taming the many EdDSAs" (Chalkias, Garillot, Nikolaenko, 2020; github.com/novifinancial/
ed25519-speccheck, cases.json): public key, signature, message. -/
def speccheck : Array (String × String × String) := #[
    ("c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac03fa", "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a0000000000000000000000000000000000000000000000000000000000000000", "8c93255d71dcab10e8f379c26200f3c7bd5f09d9bc3068d3ef4edeb4853022b6"),
    ("c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac03fa", "f7badec5b8abeaf699583992219b7b223f1df3fbbea919844e3f7c554a43dd43a5bb704786be79fc476f91d3f3f89b03984d8068dcf1bb7dfc6637b45450ac04", "9bd9f44f4dcc75bd531b56b2cd280b0bb38fc1cd6d1230e14861d861de092e79"),
    ("f7badec5b8abeaf699583992219b7b223f1df3fbbea919844e3f7c554a43dd43", "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac03fa8c4bd45aecaca5b24fb97bc10ac27ac8751a7dfe1baff8b953ec9f5833ca260e", "aebf3f2601a0c8c5d39cc7d8911642f740b78168218da8471772b35f9d35b9ab"),
    ("cdb267ce40c5cd45306fa5d2f29731459387dbf9eb933b7bd5aed9a765b88d4d", "9046a64750444938de19f227bb80485e92b83fdb4b6506c160484c016cc1852f87909e14428a7a1d62e9f22f3d3ad7802db02eb2e688b6c52fcd6648a98bd009", "9bd9f44f4dcc75bd531b56b2cd280b0bb38fc1cd6d1230e14861d861de092e79"),
    ("cdb267ce40c5cd45306fa5d2f29731459387dbf9eb933b7bd5aed9a765b88d4d", "160a1cb0dc9c0258cd0a7d23e94d8fa878bcb1925f2c64246b2dee1796bed5125ec6bc982a269b723e0668e540911a9a6a58921d6925e434ab10aa7940551a09", "e47d62c63f830dc7a6851a0b1f33ae4bb2f507fb6cffec4011eaccd55b53f56c"),
    ("cdb267ce40c5cd45306fa5d2f29731459387dbf9eb933b7bd5aed9a765b88d4d", "21122a84e0b5fca4052f5b1235c80a537878b38f3142356b2c2384ebad4668b7e40bc836dac0f71076f9abe3a53f9c03c1ceeeddb658d0030494ace586687405", "e47d62c63f830dc7a6851a0b1f33ae4bb2f507fb6cffec4011eaccd55b53f56c"),
    ("442aad9f089ad9e14647b1ef9099a1ff4798d78589e66f28eca69c11f582a623", "e96f66be976d82e60150baecff9906684aebb1ef181f67a7189ac78ea23b6c0e547f7690a0e2ddcd04d87dbc3490dc19b3b3052f7ff0538cb68afb369ba3a514", "85e241a07d148b41e47d62c63f830dc7a6851a0b1f33ae4bb2f507fb6cffec40"),
    ("442aad9f089ad9e14647b1ef9099a1ff4798d78589e66f28eca69c11f582a623", "8ce5b96c8f26d0ab6c47958c9e68b937104cd36e13c33566acd2fe8d38aa19427e71f98a473474f2f13f06f97c20d58cc3f54b8bd0d272f42b695dd7e89a8c22", "85e241a07d148b41e47d62c63f830dc7a6851a0b1f33ae4bb2f507fb6cffec40"),
    ("f7badec5b8abeaf699583992219b7b223f1df3fbbea919844e3f7c554a43dd43", "ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff03be9678ac102edcd92b0210bb34d7428d12ffc5df5f37e359941266a4e35f0f", "9bedc267423725d473888631ebf45988bad3db83851ee85c85e241a07d148b41"),
    ("f7badec5b8abeaf699583992219b7b223f1df3fbbea919844e3f7c554a43dd43", "ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffca8c5b64cd208982aa38d4936621a4775aa233aa0505711d8fdcfdaa943d4908", "9bedc267423725d473888631ebf45988bad3db83851ee85c85e241a07d148b41"),
    ("ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff", "a9d55260f765261eb9b84e106f665e00b867287a761990d7135963ee0a7d59dca5bb704786be79fc476f91d3f3f89b03984d8068dcf1bb7dfc6637b45450ac04", "e96b7021eb39c1a163b6da4e3093dcd3f21387da4cc4572be588fafae23c155b"),
    ("ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff", "a9d55260f765261eb9b84e106f665e00b867287a761990d7135963ee0a7d59dca5bb704786be79fc476f91d3f3f89b03984d8068dcf1bb7dfc6637b45450ac04", "39a591f5321bbe07fd5a23dc2f39d025d74526615746727ceefd6e82ae65c06f")
]

/-- What ed25519-dalek 1.0.1's `verify_strict`, the check Agave applies, says of each: only case 3 (mixed-order
A and R, passing with and without the cofactor) is accepted; small-order keys or R, S ≥ L, the case that needs
the cofactor, and the non-canonical encodings are all refused. -/
def speccheckAccepted : Array Bool := #[false, false, false, true, false, false, false, false, false, false, false, false]

/-- A point of order 8 (speccheck's small-order R of cases 0 and 1). -/
def torsion : Ed25519.Point :=
  match Ed25519.Point.decode (Hex.decode "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a") with
  | some p => p
  | none => Ed25519.Point.identity

def decodeOr (b : ByteArray) : Ed25519.Point :=
  match Ed25519.Point.decode b with
  | some p => p
  | none => Ed25519.Point.identity

def flipBit (b : ByteArray) (bit : Nat) : ByteArray :=
  if bit / 8 < b.size then b.set! (bit / 8) (b[bit / 8]! ^^^ (1 <<< (bit % 8).toUInt8)) else b

/-- S + L: the same scalar, written non-canonically (S < L, so it fits in 32 bytes). -/
def plusL (s : ByteArray) : ByteArray := Id.run do
  let lb := Hex.decode "edd3f55c1a631258d69cf7a2def9de1400000000000000000000000000000010"
  let mut out := ByteArray.emptyWithCapacity 32
  let mut c := 0
  for i in [0:32] do
    let v := s[i]!.toNat + lb[i]!.toNat + c
    out := out.push v.toUInt8
    c := v / 256
  return out

/-- Signature `i` of the cross-check: a fresh key and message, then one of ten kinds of signature, valid or
broken in a way some implementation has got wrong. -/
def crossCase (i : Nat) (rnd : ByteArray) : ByteArray × ByteArray × ByteArray :=
  let seed := rnd.extract 0 32
  let msg := (Sha512.hash (rnd ++ rnd)).extract 0 (rnd[40]!.toNat % 65)
  let pk := Ed25519.publicKey seed
  let sig := Ed25519.sign seed pk msg
  let bit := rnd[41]!.toNat
  let kind := i % 10
  if kind == 0 then (pk, sig, msg)
  else if kind == 1 then (pk, sig, if msg.size == 0 then msg.push 1 else flipBit msg (bit % (8 * msg.size)))
  else if kind == 2 then (pk, flipBit sig bit, msg)
  else if kind == 3 then (pk, flipBit sig (256 + bit % 253), msg)
  else if kind == 4 then (flipBit pk bit, sig, msg)
  else if kind == 5 then (pk, sig.extract 0 32 ++ plusL (sig.extract 32 64), msg)
  else if kind == 6 then
    -- A with a component of order 8, signed for: the check without the cofactor accepts it when k kills that part
    let pk2 := Ed25519.Point.encode (Ed25519.Point.add (decodeOr pk) torsion)
    (pk2, Ed25519.sign seed pk2 msg, msg)
  else if kind == 7 then (pk, Ed25519.Point.encode torsion ++ sig.extract 32 64, msg)
  else if kind == 8 then (Ed25519.Point.encode torsion, sig, msg)
  else
    -- R with a component of order 8, signed for honestly: never accepted
    let (a, pref) := Ed25519.expandSeed seed
    let r := Ed25519.scReduce (Sha512.hash (pref ++ msg))
    let rEnc := Ed25519.Point.encode (Ed25519.Point.add (Ed25519.scalarMulBase r) torsion)
    let k := Ed25519.scReduce (Sha512.hash (rEnc ++ pk ++ msg))
    (pk, rEnc ++ Ed25519.scMulAdd k a r, msg)

def check (name : String) (ok : Bool) : IO Unit :=
  IO.println (name ++ (if ok then ": ok" else ": FAIL"))

def main : IO Unit := do
  let seed := Hex.decode "28554ffdaccebd7ecb9f313a72e272e27fe3f2c7b1d15b1c6a7df5a361769dd8"
  let pk := Hex.decode "8f80338eef733ec67c601349c4a8251393b28deb722cfd0a91907744a26d3dab"
  let msg := Hex.decode ""
  let sig := Hex.decode "dad88d9f735434282a6cc50924f71eb03f10acd0f4ea598f0c7f0842c74327ed62c52f2408c0ce65212c7153739ba3957eefbd11f63cc2968c04700bdb33370c"
  check "pubkey 0" (Ed25519.publicKey seed == pk)
  check "sign 0" (Ed25519.sign seed pk msg == sig)
  check "verify 0" (Ed25519.verify pk sig msg)
  check "reject tampered msg 0" (!(Ed25519.verify pk sig (msg.push 1)))
  check "reject tampered sig 0" (!(Ed25519.verify pk (sig.set! 5 (sig[5]! ^^^ 1)) msg))
  let seed := Hex.decode "df9ecf4c79e5ad77701cfc88c196632b353149d85810a381f469f8fc05dc1b92"
  let pk := Hex.decode "cc1983469486418cd66dcdc8664677c263487b736840cfd1532e144386fa7610"
  let msg := Hex.decode "5a"
  let sig := Hex.decode "cca09d4dad0dfb5a30e8ba7d1497ba44eff91cd22838943031d215967c51ebbc54e05325b5b8d240729f695aa02666301bc9e98a5953f5fe507de54696602800"
  check "pubkey 1" (Ed25519.publicKey seed == pk)
  check "sign 1" (Ed25519.sign seed pk msg == sig)
  check "verify 1" (Ed25519.verify pk sig msg)
  check "reject tampered msg 1" (!(Ed25519.verify pk sig (msg.push 1)))
  check "reject tampered sig 1" (!(Ed25519.verify pk (sig.set! 5 (sig[5]! ^^^ 1)) msg))
  let seed := Hex.decode "35b0fad16758b58124f39f00d26061704514be4e39c1e03b7b23534afd6081e3"
  let pk := Hex.decode "88166617f91bc145b243c2ae6e1088f1208bf17311cca74dbf032fee25b219e0"
  let msg := Hex.decode "331ba04fd5052a4415794fe87c86bb8b8eca6abfd89d75702c2b7767298a927088"
  let sig := Hex.decode "e6a44c15baedd1b70a957389451ad553cf43fca03c793ed58bb508717a6b6d358a065130ad1654085fdce5e64ff27f47c2d6b330a0f3c9cab8ef9b5d1c088e01"
  check "pubkey 2" (Ed25519.publicKey seed == pk)
  check "sign 2" (Ed25519.sign seed pk msg == sig)
  check "verify 2" (Ed25519.verify pk sig msg)
  check "reject tampered msg 2" (!(Ed25519.verify pk sig (msg.push 1)))
  check "reject tampered sig 2" (!(Ed25519.verify pk (sig.set! 5 (sig[5]! ^^^ 1)) msg))
  let seed := Hex.decode "b9e1e9b068c94af0129d20f775a395e4e0ab28cd2026f45eea0821b72bf58d93"
  let pk := Hex.decode "6f97404947a00311785785217b1759b002cbae16da26e0801f0dcbe4e00d5f45"
  let msg := Hex.decode "5339531a19c97e8534d0f021f5bb43d9c20b031e06f611382d51c14887d49c875bc5b79a92849fbf999463ebddb5acb42d255545734e4da7fddd051142e11616"
  let sig := Hex.decode "a8cdb904b8398a5670b9cd7bd91fb1bc032e7f59769911d3a99f9cbf9c47d59f560271e85e53fd592ecf932cbce0b2b7ca277f1b5d50d343f451e8332a9cf000"
  check "pubkey 3" (Ed25519.publicKey seed == pk)
  check "sign 3" (Ed25519.sign seed pk msg == sig)
  check "verify 3" (Ed25519.verify pk sig msg)
  check "reject tampered msg 3" (!(Ed25519.verify pk sig (msg.push 1)))
  check "reject tampered sig 3" (!(Ed25519.verify pk (sig.set! 5 (sig[5]! ^^^ 1)) msg))
  let pk := Hex.decode "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
  let sig := Hex.decode "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
  check "rfc8032 test 1" (Ed25519.verify pk sig ByteArray.empty)
  check "rfc8032 test 2" (Ed25519.verify (Hex.decode "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c")
    (Hex.decode "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00")
    (Hex.decode "72"))
  check "rfc8032 test 3" (Ed25519.verify (Hex.decode "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025")
    (Hex.decode "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a")
    (Hex.decode "af82"))
  for h : i in [0:speccheck.size] do
    let (pk, sig, msg) := speccheck[i]'h.upper
    let want := speccheckAccepted[i]!
    let got := Ed25519.verify (Hex.decode pk) (Hex.decode sig) (Hex.decode msg)
    let reference := Ed25519.verifyReference (Hex.decode pk) (Hex.decode sig) (Hex.decode msg)
    check s!"speccheck case {i}: {if want then "accepted" else "refused"}" (got == want && reference == want)
  -- the fast verification against the plain one, on signatures of every kind
  let mut rnd := Sha512.hash "verify against verifyReference".toUTF8
  let mut agree := 0
  let mut accepted := 0
  let cases := 120
  for i in [0:cases] do
    rnd := Sha512.hash rnd
    let (pk, sig, msg) := crossCase i rnd
    let fast := Ed25519.verify pk sig msg
    if fast == Ed25519.verifyReference pk sig msg then
      agree := agree + 1
    if fast then
      accepted := accepted + 1
  IO.println s!"verify and verifyReference agree on {agree} of {cases} signatures ({accepted} accepted)"
  IO.println (Hex.encode (Ed25519.Point.encode Ed25519.basePoint))
  IO.println (Hex.encode (Ed25519.Fe.toBytes (Ed25519.Fe.invert (Ed25519.Fe.add Ed25519.Fe.one Ed25519.Fe.one))))

  -- "is this a point of the curve?", asked of every derived address: the Jacobi symbol must answer as decoding does
  let mut candidate := Sha512.hash "on the curve or off it".toUTF8
  let mut onCurve := 0
  let mut same := 0
  for i in [0:400] do
    candidate := Sha512.hash candidate
    -- every twentieth is a small or a very large y, with either sign bit
    let special : ByteArray := Id.run do
      let mut z := ByteArray.emptyWithCapacity 32
      z := z.push (i / 20).toUInt8
      for _ in [1:31] do
        z := z.push (if i % 40 == 0 then 0 else 255)
      return z.push (if i % 40 == 0 then (i / 40 % 2 * 128).toUInt8 else (127 + i / 40 % 2 * 128).toUInt8)
    let bytes := if i % 20 == 0 then special else candidate.extract 0 32
    let decoded := (Ed25519.Point.decode bytes).isSome
    if decoded then
      onCurve := onCurve + 1
    if decoded == Ed25519.Point.isOnCurve bytes then
      same := same + 1
  IO.println s!"on the curve: {onCurve} of 400 candidates; the symbol and decoding agree on {same}"
