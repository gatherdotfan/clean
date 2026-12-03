import Solana.Block

/-! `Block.verifyFrom` when part of a block's entries was checked already, as its shreds arrived
(`Block.entriesFrom`, its `pre`). What it reports must be what checking the whole block from nothing
reports (`Block.verifyWith`): when the parent's blockhash is known, the first entry must follow it
whether or not it was checked before; and a `pre` that failed fails the block. -/

def seed : ByteArray := Sha256.hash "a leader".toUTF8
def parentHash : ByteArray := Sha256.hash "the parent's blockhash".toUTF8

/-- A block of two batches of ticks after the parent's blockhash, and its first batch's end. -/
def block : Array ByteArray × Nat := Id.run do
  let (one, h1) := Block.entries parentHash (Array.replicate 3 (Array.emptyWithCapacity 0))
  let (two, h2) := Block.entries h1 (Array.replicate 5 (Array.emptyWithCapacity 0))
  let (shreds, _) := Block.make seed (Ed25519.publicKey seed) 1000 999 1 (Sha256.hash "a chained root".toUTF8) h2 #[one, two]
  let mut data : Array ByteArray := Array.emptyWithCapacity shreds.size
  for p in shreds do
    if (Shred.parse p).isData then
      data := data.push p
  let mut firstEnd := data.size
  for h : i in [0:data.size] do
    if firstEnd == data.size && (Shred.parse data[i]).flags &&& Shred.flagDataComplete != 0 then
      firstEnd := i + 1
  return (data, firstEnd)

def show (r : Block.Report) : String :=
  if r.error != "" then r.error
  else s!"passes, {r.entries} entries, {r.hashes} hashes, linked {r.linked}, blockhash {Hex.encode (r.blockhash.extract 0 4)}"

def same (a b : Block.Report) : Bool :=
  a.error == b.error && a.entries == b.entries && a.ticks == b.ticks && a.hashes == b.hashes && a.linked == b.linked &&
    a.blockhash == b.blockhash && a.firstHash == b.firstHash

def main : IO Unit := do
  let (data, firstEnd) := block
  let key := Ed25519.publicKey seed
  let first := Shred.parse data[0]!
  let pre := Block.entriesFrom data firstEnd Block.Progress.none first
  IO.println s!"{data.size} shreds; the first batch, checked as it arrived: {pre.entries} entries, {pre.hashes} hashes{if pre.error == "" then "" else s!" ({pre.error})"}"
  let wrong := Sha256.hash "some other blockhash".toUTF8
  let cases : Array (String × ByteArray) := #[("the parent's blockhash not known", ByteArray.empty),
    ("the parent's blockhash", parentHash), ("another blockhash", wrong)]
  for c in cases do
    let whole := Block.verifyWith data key 0 c.2 ByteArray.empty true
    let after := Block.verifyFrom data key 0 c.2 ByteArray.empty true pre
    IO.println s!"{c.1}: {show after}; as checked from nothing: {same after whole}"
  let failedPre := { pre with error := "proof of history breaks at entry 1" }
  IO.println s!"after a first batch that failed: {show (Block.verifyFrom data key 0 parentHash ByteArray.empty true failedPre)}"
