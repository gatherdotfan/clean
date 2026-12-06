import Solana.Alpenglow
import Sys

/-! Compare the packed authorised voters and the selected entry against the previous
implementation. An entry's key depends on its position, so duplicates exercise which key wins. -/

def oldByEpoch (voters : ByteArray) : ByteArray := Id.run do
  let count := min (Wire.u64 voters 0).toNat ((voters.size - min voters.size 8) / 40)
  let mut entries : Array ByteArray := Array.emptyWithCapacity count
  for k in [0:count] do
    let e := voters.extract (8 + 40 * k) (48 + 40 * k)
    let epoch := Wire.u64 e 0
    -- (insertion: an equal epoch is replaced, a larger one moves along)
    let mut placed := false
    let mut next : Array ByteArray := Array.emptyWithCapacity (entries.size + 1)
    for x in entries do
      if !placed && Wire.u64 x 0 == epoch then
        next := next.push e
        placed := true
      else if !placed && Wire.u64 x 0 > epoch then
        next := (next.push e).push x
        placed := true
      else
        next := next.push x
    entries := if placed then next else next.push e
  let mut out := Wire.putU64 (ByteArray.emptyWithCapacity (8 + 40 * entries.size)) entries.size.toUInt64
  for x in entries do
    out := out ++ x
  return out

def oldVoterAt (voters : ByteArray) (epoch : UInt64) : ByteArray := Id.run do
  let count := (Wire.u64 voters 0).toNat
  -- (an entry past the end would read as epoch 0 and no key)
  if count > voters.size then
    return ByteArray.empty
  let mut found := ByteArray.empty
  for k in [0:count] do
    if Wire.u64 voters (8 + 40 * k) <= epoch then
      found := voters.extract (8 + 40 * k) (48 + 40 * k)
  return found

def pack (epochs : Array UInt64) (salt : UInt8) : ByteArray := Id.run do
  let mut out := Wire.putU64 (ByteArray.emptyWithCapacity (8 + 40 * epochs.size)) epochs.size.toUInt64
  for h : i in [0:epochs.size] do
    out := Wire.putU64 out (epochs[i]'h.upper)
    for j in [0:32] do
      out := out.push (salt + i.toUInt8 + j.toUInt8)
  return out

def agrees (input : ByteArray) : Bool := Id.run do
  let voters := Alpenglow.byEpoch input
  let reference := oldByEpoch input
  if voters != reference then return false
  for epoch in #[(0 : UInt64), 1, 7, 42, 63, 64, 0x8000000000000000, 0xffffffffffffffff] do
    if Alpenglow.voterAt voters epoch != oldVoterAt reference epoch then return false
    if Alpenglow.voterAt input epoch != oldVoterAt input epoch then return false
  return true

def main : IO Unit := do
  let mut ordered : Array UInt64 := #[]
  for i in [0:64] do ordered := ordered.push i.toUInt64
  let packed := pack ordered 0
  let normalized := Alpenglow.byEpoch packed
  -- In the deployed binary this checks the allocation property directly. The equivalence
  -- comparisons below run under both compilers.
  if Fast.compiled && Unsafe.addr packed != Unsafe.addr normalized then
    IO.println "canonical input was copied"
  let mut cases := #[pack #[] 0, pack #[9] 0, packed, pack ordered 101,
    pack #[0xffffffffffffffff, 0, 0x8000000000000000, 0xffffffffffffffff] 23]
  for step in [0:20] do
    let mut epochs : Array UInt64 := #[]
    for i in [0:64] do
      epochs := epochs.push (((63 - i) * (step + 1) % (step + 7)).toUInt64)
    cases := cases.push (pack epochs step.toUInt8)
  -- Invalid counts, incomplete last entries and trailing bytes are trimmed as before.
  let short := pack #[3, 5, 5, 2] 17
  for n in [0:short.size] do
    cases := cases.push (short.extract 0 n)
  cases := cases.push (short.push 99)
  cases := cases.push (Wire.putU64 ByteArray.empty 0xffffffffffffffff ++ short)
  let mut n := 0
  for input in cases do
    if agrees input then n := n + 1
  IO.println s!"packed bytes and epoch lookups agree on {n}/{cases.size} voter lists"
