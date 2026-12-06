-- Structure instances laid out the ways official Lean accepts. It parses the fields with `sepByIndent`: each
-- must start at or right of the first field's column. leanc applies the same rule (tests/leanc_checks.sh shows
-- it rejecting a field left of that column).
structure Point where
  x : Nat
  y : Nat
  z : Nat

def show3 (p : Point) : String := s!"{p.x} {p.y} {p.z}"

-- `{ p with` at the end of the line, then each field on its own line
def bump (p : Point) : Point :=
  { p with
    x := p.x + 1,
    z := p.z + 1 }

def main : IO Unit := do
  let a : Point := { x := 1, y := 2, z := 3 }
  -- each field on its own line, under the first
  let b : Point := {
    x := 4,
    y := 5,
    z := 6 }
  -- `{ p with` at the end of the line, then the fields
  let c := { a with
    x := 7, y := 8 }
  -- the first field on the `{ p with` line, a later one at its column
  let d := { b with x := 10,
                    z := 12 }
  -- and right of it
  let e := { c with y := 13,
                      z := 14 }
  -- the plain form continued at the first field's column, with a trailing comma
  let f : Point := { x := 15,
                     y := 16, z := 17, }
  for p in #[a, b, c, d, e, f, bump f] do
    IO.println (show3 p)
