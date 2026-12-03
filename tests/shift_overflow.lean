/-! A number other than 0 shifted left by 64 or more leaves 64 bits: the program must stop. -/

def shl (x n : Nat) : Nat := x <<< n

def main : IO Unit := do
  IO.println s!"{shl 0 64}"
  IO.println s!"{shl 1 64}"
  IO.println "unreachable"
