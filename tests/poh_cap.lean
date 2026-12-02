import Solana.Entry
import Encoding.Hex

/-! An entry's count of hashes is read from the block: one past `Entry.maxHashes` (a slot's worth) is
refused before any hashing, so the largest count a block could carry costs nothing. Counts up to it are
recomputed as before. -/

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
