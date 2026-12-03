/-! `Char.ofNat` of a number that is no character (a UTF-16 surrogate, 0xD800 to 0xDFFF, or past
0x10FFFF) is the character 0, in Lean as here, whether the number is known when compiling or not. -/

def code (n : Nat) : Nat := (Char.ofNat n).toNat

def main : IO Unit := do
  IO.println s!"known: {(Char.ofNat 65).toNat} {(Char.ofNat 0xD7FF).toNat} {(Char.ofNat 0xD800).toNat} {(Char.ofNat 0xDFFF).toNat} {(Char.ofNat 0xE000).toNat} {(Char.ofNat 0x10FFFF).toNat} {(Char.ofNat 0x110000).toNat}"
  let mut s := ""
  for n in #[0, 65, 0xD7FF, 0xD800, 0xDBFF, 0xDC00, 0xDFFF, 0xE000, 0x10FFFF, 0x110000, 0x1000041, 0x100000041, 0xFFFFFFFFFFFFFFFF] do
    s := s ++ s!" {code n}"
  IO.println s!"computed:{s}"
  IO.println s!"string: {("".push (Char.ofNat 0xD800)).utf8ByteSize} {("".push (Char.ofNat 0x1F600)).utf8ByteSize}"
