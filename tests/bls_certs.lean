import Solana.Alpenglow

/-! Certificates that a block is final, good and bad, over 48 validators (stake falling with rank, a BLS key
each from a secret of its own), through `Alpenglow.finalProven` and `Alpenglow.signedStake`: the keys of
those a bitmap names added up both ways (the named ones, when they are fewer; everyone's less the others,
when they are more), and every way a certificate can be wrong that does not hold. The aggregate of a set
of signers is the message's point times the sum of their secrets, which is the sum of their signatures. -/

open Bls12381

def count : Nat := 48

def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

def secretOf (k : Nat) : UInt64 := (mix (k.toUInt64 + 77) >>> 1) ||| 1

def stakeOf (k : Nat) : UInt64 := 30000000000000000 / (k.toUInt64 + 25)

def bitmapOf (ranks : Array Nat) (n : Nat) : ByteArray := Id.run do
  let mut b := Fast.pushZeros (Fast.push16 (ByteArray.empty.push 0) n.toUInt64) ((n + 7) / 8)
  for r in ranks do
    b := b.set! (3 + r / 8) (b[3 + r / 8]! ||| (1 <<< (r % 8).toUInt8))
  return b

/-- The ranks below `count` but those `r` modulo `m`. -/
def ranksBut (m r : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := Array.emptyWithCapacity count
  for k in [0:count] do
    if k % m != r then
      out := out.push k
  return out

/-- The ranks below `n`. -/
def ranksBelow (n : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := Array.emptyWithCapacity n
  for k in [0:n] do
    out := out.push k
  return out

def signed (message : ByteArray) (ranks : Array Nat) : ByteArray := Id.run do
  let mut lo : UInt64 := 0
  let mut hi : UInt64 := 0
  for r in ranks do
    let t := lo + secretOf r
    hi := hi + (if t < lo then 1 else 0)
    lo := t
  return ((hashToCurve message Alpenglow.voteDomain).scale #[lo, hi]).toBytes true

def footer (slot : UInt64) (block : ByteArray) (signatures bitmaps : Array ByteArray) : Alpenglow.Certs := Id.run do
  let mut b := Wire.putU64 (ByteArray.empty.push 1) slot ++ block
  for k in [0:signatures.size] do
    if k == 1 then
      b := b.push 1
    b := Wire.putU16 (b ++ signatures[k]!) bitmaps[k]!.size.toUInt64 ++ bitmaps[k]!
  if signatures.size == 1 then
    b := b.push 0
  return Alpenglow.parse ((b.push 0).push 0)

def fast (s : Alpenglow.Signers) (slot : UInt64) (block sig bitmap : ByteArray) (v : UInt64) : Bool :=
  Alpenglow.finalProven (footer slot block #[sig] #[bitmap]) s v

def slow (s : Alpenglow.Signers) (slot : UInt64) (block a b : ByteArray) (bitsA bitsB : Array Nat) (v : UInt64) : Bool :=
  Alpenglow.finalProven (footer slot block #[a, b] #[bitmapOf bitsA count, bitmapOf bitsB count]) s v

def main : IO Unit := do
  let mut voters : Array Snapshot.Voter := Array.emptyWithCapacity count
  for k in [0:count] do
    let key := generator.scale #[secretOf k]
    voters := voters.push ⟨Sha256.hash (ByteArray.empty.push k.toUInt8), Sha256.hash ((ByteArray.empty.push 1).push k.toUInt8),
      stakeOf k, key.toBytes false, ByteArray.empty, 0⟩
  let s := Alpenglow.signers 900 voters
  IO.println s!"{s.keys.size} validators, stake {s.total}, their keys added {Hex.encode (s.all.toBytes false)}"
  let version : UInt64 := 50093
  let slot : UInt64 := 477663900
  let block := Sha256.hash "a block".toUTF8
  let forBlock := Alpenglow.vote 1 slot block version
  let forSlot := Alpenglow.vote 2 slot ByteArray.empty version
  -- most of them (all but four), a few (the top ten), and the two sets of a slow finalisation
  let most := ranksBut 13 5
  let few := ranksBelow 10
  let final := ranksBut 7 3
  let forIt := ranksBut 5 1
  let good := signed forBlock most
  let byFew := signed forBlock few
  let outsider := 5
  let stray := (mapToCurve ⟨small 5, small 6⟩).toBytes true
  IO.println s!"stake of the most: {Alpenglow.signedStake s (bitmapOf most count) good forBlock}, of the few: {Alpenglow.signedStake s (bitmapOf few count) byFew forBlock}, of one: {Alpenglow.signedStake s (bitmapOf #[17] count) (signed forBlock #[17]) forBlock}, of all: {Alpenglow.signedStake s (bitmapOf (ranksBelow count) count) (signed forBlock (ranksBelow count)) forBlock}"
  IO.println s!"the most, a bitmap naming one more: {Alpenglow.signedStake s (bitmapOf (most.push outsider) count) good forBlock}; one fewer: {Alpenglow.signedStake s (bitmapOf most.pop count) good forBlock}; another of them: {Alpenglow.signedStake s (bitmapOf ((most.pop).push outsider) count) good forBlock}"
  IO.println s!"the few, a bitmap naming one more: {Alpenglow.signedStake s (bitmapOf (few.push 30) count) byFew forBlock}; one fewer: {Alpenglow.signedStake s (bitmapOf few.pop count) byFew forBlock}"
  IO.println s!"a signature of another block: {Alpenglow.signedStake s (bitmapOf most count) (signed (Alpenglow.vote 1 slot (Sha256.hash block) version) most) forBlock}; of the other vote: {Alpenglow.signedStake s (bitmapOf most count) (signed forSlot most) forBlock}; by the few for the most: {Alpenglow.signedStake s (bitmapOf most count) byFew forBlock}"
  IO.println s!"a byte of the signature changed: {Alpenglow.signedStake s (bitmapOf most count) (good.set! 95 (good[95]! ^^^ 1)) forBlock}; its sign flag: {Alpenglow.signedStake s (bitmapOf most count) (good.set! 0 (good[0]! ^^^ 0x20)) forBlock}; not compressed: {Alpenglow.signedStake s (bitmapOf most count) (good.set! 0 (good[0]! &&& 0x7f)) forBlock}; short: {Alpenglow.signedStake s (bitmapOf most count) (good.extract 0 95) forBlock}"
  IO.println s!"a signature on the curve outside the group: {Alpenglow.signedStake s (bitmapOf most count) stray forBlock}; the point at infinity: {Alpenglow.signedStake s (bitmapOf most count) (Point.infinity.toBytes true) forBlock}; and nobody named: {Alpenglow.signedStake s (bitmapOf #[] count) (Point.infinity.toBytes true) forBlock}"
  IO.println s!"a rank nobody has: {Alpenglow.signedStake s (bitmapOf (most.push count) (count + 1)) good forBlock}; a bitmap of another kind: {Alpenglow.signedStake s ((bitmapOf most count).set! 0 1) good forBlock}"
  IO.println s!"fast: {fast s slot block good (bitmapOf most count) version}; another shred version: {fast s slot block good (bitmapOf most count) (version + 1)}; the few: {fast s slot block byFew (bitmapOf few count) version}; one more named: {fast s slot block good (bitmapOf (most.push outsider) count) version}"
  IO.println s!"slow: {slow s slot block (signed forSlot final) (signed forBlock forIt) final forIt version}; the aggregates swapped: {slow s slot block (signed forBlock forIt) (signed forSlot final) final forIt version}; the bitmaps swapped: {slow s slot block (signed forSlot final) (signed forBlock forIt) forIt final version}; the few for the block: {slow s slot block (signed forSlot final) byFew final few version}"
