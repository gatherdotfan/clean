/-! A bound proven on one path must not be used on another. `n * n` is the same term on both paths of
`g`, but only the first knows `n < 256`; after they join, `m * m` may not fit in 64 bits and must stop
the program, not wrap around to a wrong answer. -/

def g (n : Nat) : Nat := Id.run do
  let mut r := 0
  if n < 256 then r := n * n
  let m := n * n
  return r + m * m

def main : IO Unit := do
  IO.println s!"g 3 = {g 3}"
  IO.println s!"{g 1048576}"
  IO.println "unreachable"
