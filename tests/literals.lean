/-! Number literals at the edge of 64 bits, in each base: the largest that fit, and leading zeros past
sixteen hex digits (or sixty-four binary ones), which change nothing. One past the largest does not
compile (leanc represents Nat as a 64-bit word), in every base. -/

def main : IO Unit := do
  let h : Nat := 0xFFFF_FFFF_FFFF_FFFF
  let b : Nat := 0b1111111111111111111111111111111111111111111111111111111111111111
  let d : Nat := 18446744073709551615
  IO.println s!"largest: hex {h}, binary {b}, decimal {d}, all equal: {h == b && b == d}"
  let z : Nat := 0x0000_0000_0000_0000_0000_0001
  let zb : Nat := 0b00000000000000000000000000000000000000000000000000000000000000000000000010
  IO.println s!"leading zeros: {z}, {zb}"
  let u : UInt64 := 0x8000_0000_0000_0000
  IO.println s!"the top bit: {u}, {0x7FFF_FFFF_FFFF_FFFF + 1 == (0x8000_0000_0000_0000 : Nat)}"
