import RunProgram

def main : IO Unit := do
  for text in #["0", "9999999999999999999", "10000000000000000000", "18446744073709551615",
      "18446744073709551616", "000000000000000000001", "", "2x"] do
    match RunProgram.number text with
    | some n => IO.println s!"'{text}' = {n}"
    | none => IO.println s!"'{text}' is invalid"
