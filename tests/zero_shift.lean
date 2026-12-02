/-! `0 <<< n` on Nat is 0 for every `n`, also when `n` is only known at run time and is 64 or more.
Numbers that are not 0 shift as before. -/

def shl (x n : Nat) : Nat := x <<< n

def main : IO Unit := do
  let mut s := ""
  for n in #[0, 1, 63, 64, 65, 100, 1000, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF] do
    s := s ++ s!" {shl 0 n}"
  IO.println s!"0 <<< n:{s}"
  IO.println s!"1 <<< n: {shl 1 0} {shl 1 1} {shl 1 63}"
  IO.println s!"others: {shl 0xFF 56} {shl 3 62} {shl 0x123456789 20}"
  IO.println s!"known: {(0 : Nat) <<< 64} {(0 : Nat) <<< 200}"
