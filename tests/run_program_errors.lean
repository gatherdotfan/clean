import RunProgram

def main : IO Unit := do
  let codes : Array UInt64 := #[42, 0x100000000, 0x200000000, 0x200000001, 0xe00000000, 0x1900000000, 0x1b00000000]
  let failure : Sbpf.State := ⟨#[], 0, #[], ByteArray.empty, Sbpf.programFailed, 0, "", #[], ByteArray.empty⟩
  for code in codes do
    IO.println s!"standalone {RunProgram.outcome { failure with r0 := code }}, transaction {Bank.programError code}"
