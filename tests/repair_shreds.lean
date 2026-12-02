import Solana.Block

/-! Which shreds that came by repair are taken (`Block.fromLeader`): those of a set whose root the slot's
leader signed, with one signature checked for each set. On a real block of mainnet
(`tests/blocks/mainnet-474319150.block`, its leader's key and its 320 data shreds). -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

/-- How many of `shreds` are taken as `leader`'s, and how many signatures that took. -/
def taken (leader : ByteArray) (shreds : Array ByteArray) : Nat × Nat := Id.run do
  let mut signed : Array ByteArray := Array.emptyWithCapacity 16
  let mut n := 0
  for p in shreds do
    let (mine, s) := Block.fromLeader leader signed p
    signed := s
    if mine then
      n := n + 1
  return (n, signed.size)

def main : IO Unit := do
  let file ← IO.FS.readBinFile "tests/blocks/mainnet-474319150.block"
  let leader := file.extract 8 40
  let mut shreds : Array ByteArray := Array.emptyWithCapacity 512
  for i in [0:(file.size - 104) / Shred.dataPayload] do
    shreds := shreds.push (file.extract (104 + Shred.dataPayload * i) (104 + Shred.dataPayload * (i + 1)))
  let (n, sets) := taken leader shreds
  IO.println s!"the block's {shreds.size} shreds, its leader known: {n} taken, {sets} signatures checked (one for each set)"
  let (other, _) := taken (key "somebody else") shreds
  IO.println s!"the same shreds as another's: {other} taken"
  let (unknown, _) := taken ByteArray.empty shreds
  IO.println s!"with no leader known: {unknown} taken, to be checked with the block"
  -- one byte of a shred's data changed: it leads to another root, which the leader did not sign
  let p := shreds[37]!
  let damaged := p.set! 120 (p[120]! ^^^ 1)
  let (fresh, _) := taken leader #[damaged]
  let (afterOthers, _) := taken leader (shreds.push damaged)
  IO.println s!"a shred with a byte of its data changed: taken {fresh == 1}; after the right ones of its set: {afterOthers - shreds.size == 1}"
  -- its signature replaced by another of the leader's (from another set): the root is still not the one signed
  let q := shreds[300]!
  let swapped := q.extract 0 64 ++ p.extract 64 p.size
  let (swappedTaken, _) := taken leader #[swapped]
  IO.println s!"a shred carrying the signature of another set: taken {swappedTaken == 1}"
  let (short, _) := taken leader #[p.extract 0 40]
  let (empty, _) := taken leader #[ByteArray.empty]
  IO.println s!"too short to hold a signature: taken {short == 1}; empty: taken {empty == 1}"
