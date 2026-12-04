import Solana.SbpfBase

/-! The table that finds the accounts a block changes (`Sbpf.accountLinkGrowing`, `RunReplay.step`'s
`touchedSlots`) must take each new account in place. When `accountLinkGrowing` read its `slots` after taking
them (`let mut t := slots`, then `slots.size`), the parameter kept a second reference to the table until it
returned, and every link copied the whole table: the 40,000 accounts below, linked as a block's executor
links them, would copy about 5 billion entries (minutes) instead of finishing in milliseconds. Each account
must then be found where it was put. Native only: the official interpreter takes minutes here. -/

/-- A 32-byte address of its own for each `n` (bytes 8 to 24 are those `Sbpf.slotOf` places it by). -/
def keyOf (n : UInt64) : ByteArray :=
  Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (ByteArray.emptyWithCapacity 32) 9) n) (n * 0x9E3779B97F4A7C15)) 9

def main : IO Unit := do
  let mut touched : Array Sbpf.Account := Array.emptyWithCapacity 4096
  let mut touchedSlots : Array UInt64 := Array.replicate 65536 0
  let t0 ← IO.monoMsNow
  for i in [0:40000] do
    let key := keyOf i.toUInt64
    if Sbpf.accountAt touchedSlots touched key == Sbpf.notFound then
      touchedSlots := Sbpf.accountLinkGrowing touchedSlots touched key
      touched := touched.push ⟨key, ByteArray.empty, i.toUInt64, ByteArray.empty, false⟩
  let t1 ← IO.monoMsNow
  let mut found := 0
  for i in [0:40000] do
    let key := keyOf i.toUInt64
    if Sbpf.accountAt touchedSlots touched key == i then
      found := found + 1
  IO.println s!"accounts {touched.size}, each found where it was put: {found}"
  IO.println (if t1 - t0 < 3000 then "in place" else "TOO SLOW: the table is being copied")
