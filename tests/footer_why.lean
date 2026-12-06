import RunReplay

/-! Why a block's footer was not worked out ahead, as `leansol replay --timing` says it (`RunReplay.Footer.whyNot`,
`Footer.changed`, `Footer.howChanged`): not tried, and why; not begun, with the block's waits for an answer
(each counted once) and how many found one there at once; or an account the footer read that changed while
the block ran, which, and what of it. A vote account whose lamports alone changed is no reason: the footer
takes it as it is now. -/

open RunReplay

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

def main : IO Unit := do
  let empty : World := ⟨Array.emptyWithCapacity 0, Array.emptyWithCapacity 0, Held.empty 1024,
    Array.emptyWithCapacity 0, Held.empty 1024, ByteArray.empty, AccountCache.off, Held.empty 1⟩
  let vote : Sbpf.Account := ⟨key "vote", Bank.voteProgram, 1000000, Sbpf.zeros ByteArray.empty 3762, false⟩
  let fresh := Footer.start (Array.emptyWithCapacity 0) 0
  let begun : Footer := { fresh with stage := 3, reads := #[vote] }
  IO.println (fresh.whyNot "as a leader" 0 0 ByteArray.empty "")
  IO.println (fresh.whyNot "" 0 0 ByteArray.empty "")
  IO.println (fresh.whyNot "" 12 9 ByteArray.empty "")
  -- (the vote account paid into: its lamports alone changed)
  let paid := empty.keep { vote with lamports := 2500000 } true
  let (_, changed) ← begun.changed paid
  IO.println s!"its lamports alone changed: a reason not to take it ahead: {changed.size != 0}"
  -- (its data changed: a reason)
  let rewritten := empty.keep { vote with lamports := 2500000, data := Sbpf.zeros ByteArray.empty 3731 } true
  let (_, changed2) ← begun.changed rewritten
  let how ← begun.howChanged rewritten changed2
  IO.println (begun.whyNot "" 4 1 changed2 how)
