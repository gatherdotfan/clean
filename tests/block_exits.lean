/-! What is learned on the way to a block's end is not known after the block when a `return` may have
left it sooner. Here the end of the inner block knows `n < 256`, but what follows it runs for every `n`:
`q * q` may not fit in 64 bits and must stop the program, not wrap around to a wrong answer. -/

def h (n : Nat) : Nat :=
  let k := Id.run do
    if n >= 256 then return 0
    return 1
  let m := n * n
  let q := m * m
  k + q * q

def main : IO Unit := do
  IO.println s!"h 3 = {h 3}"
  IO.println s!"{h 1048576}"
  IO.println "unreachable"
