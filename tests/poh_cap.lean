import Solana.Entry
import Solana.Block
import Encoding.Hex

/-! An entry's count of hashes is read from the block: one past `Entry.maxHashes` (a slot's worth) is
refused before any hashing, so the largest count a block could carry costs nothing. Counts up to it are
recomputed as before.

The bound holds for a block's entries together, not only each entry's: counted before any hash is
recomputed, across the stretches the follow tile checks a block in as its shreds arrive
(`Block.entriesFrom`), so a leader cannot have more done by cutting its block into more batches. -/

/-- A batch of one entry with no transactions that says it stands for `n` hashes (its hash is the one
for a single hash after `previous`, so it holds only for `n` = 1). -/
def claiming (previous : ByteArray) (n : UInt64) : ByteArray :=
  let b := (Block.entries previous #[#[]]).1
  (Fast.push64 ByteArray.empty n).copySlice 0 b 8 8

/-- The data shreds of a block of these batches, made and signed under a key of our own; and where the
first batch ends (one past its last shred). -/
def block (pieces : Array ByteArray) : Array ByteArray × Nat := Id.run do
  let seed := Sha256.hash "a leader".toUTF8
  let (shreds, _) := Block.make seed (Ed25519.publicKey seed) 1000 999 1 (Sha256.hash "a chained root".toUTF8)
    (Sha256.hash "the parent's blockhash".toUTF8) pieces
  let mut data : Array ByteArray := Array.emptyWithCapacity shreds.size
  for p in shreds do
    if (Shred.parse p).isData then
      data := data.push p
  let mut firstEnd := data.size
  for h : i in [0:data.size] do
    if firstEnd == data.size && (Shred.parse data[i]).flags &&& Shred.flagDataComplete != 0 then
      firstEnd := i + 1
  return (data, firstEnd)

/-- What failed: slot 1000 is the first of a leader's window, where a failure is held (`pending`) until the
block's end, in case an `UpdateParent` marker follows and forgives it (fast leader handover). -/
def failure (p : Block.Progress) : String := if p.error != "" then p.error else p.pending

def main : IO Unit := do
  let start := Sha256.hash "a parent's blockhash".toUTF8
  let mixin := Sha256.hash "a root of signatures".toUTF8
  IO.println s!"the cap: {Entry.maxHashes} hashes"
  let mut small : Array UInt64 := Array.emptyWithCapacity 4
  small := ((small.push 0).push 1).push 2
  small := small.push 1000
  for n in small do
    let e := Entry.expectedWith start n ByteArray.empty
    IO.println s!"{n} hashes, no transactions: {Hex.encode (e.extract 0 8)} (as by hand: {e == Entry.iterate start n})"
  let withTx := Entry.expectedWith start 3 mixin
  IO.println s!"3 hashes, mixing in transactions: {Hex.encode (withTx.extract 0 8)} (as by hand: {withTx == Sha256.hash (Entry.iterate start 2 ++ mixin)})"
  let mut large : Array UInt64 := Array.emptyWithCapacity 3
  large := ((large.push (Entry.maxHashes + 1)).push 0x8000000000000000).push 0xffffffffffffffff
  for n in large do
    IO.println s!"{n} hashes: refused, matching no entry: {(Entry.expectedWith start n mixin).size == 0}"
  -- a block of two batches, each an entry that says it stands for 3,000,000 hashes: 6,000,000 together
  let start2 := Sha256.hash "the parent's blockhash".toUTF8
  let (data, firstEnd) := block #[claiming start2 3000000, claiming start2 3000000]
  let first := Shred.parse data[0]!
  let one := Block.entriesFrom data firstEnd Block.Progress.none first
  IO.println s!"the first batch alone: {if failure one == "" then "passes" else failure one}, {one.counted} hashes counted"
  let two := Block.entriesFrom data data.size one first
  IO.println s!"then the rest, as the follow tile checks it: {failure two}"
  let whole := Block.entriesFrom data data.size Block.Progress.none first
  IO.println s!"the whole block at once: {failure whole}"
  -- 4,000,000 together (3,999,999, then 0, then the closing tick's 1) is not past the bound: the block
  -- fails, but on its proof of history, where the tick says one hash, at no cost
  let (fits, _) := block #[claiming start2 3999999, claiming start2 0]
  IO.println s!"3,999,999, then 0, then a tick of 1: {failure (Block.entriesFrom fits fits.size Block.Progress.none (Shred.parse fits[0]!))}"
