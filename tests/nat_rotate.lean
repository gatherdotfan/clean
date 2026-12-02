/-! A rotation written on Nat is not one: `x <<< 56` keeps every bit, and when it does not fit in 64 bits
the program must stop, not take the rotate instruction that fixed-width types use for this form. -/

def rot (x : Nat) : Nat := (x >>> 8) ||| (x <<< 56)

def rot64 (x : UInt64) : UInt64 := (x >>> 8) ||| (x <<< 56)

def main : IO Unit := do
  IO.println s!"UInt64: {rot64 0x1234}"
  IO.println s!"Nat that fits: {rot 0xFF}"
  IO.println s!"{rot 0x1234}"
  IO.println "unreachable"
