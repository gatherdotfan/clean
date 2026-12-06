import RunBlock

/-! A resumed fetch counts only occupied slots in its requested range. A zero budget and no peers
isolate the accounting before any I/O on the port. -/
def main : IO Unit := do
  let saved := "saved".toUTF8
  let empty := ByteArray.empty
  let port : Udp.Port := ⟨0, Uring.Ring.off, Xdp.Port.off, 0⟩
  let (partialBlock, _) ← RunBlock.fetchFrom port empty empty #[] 1 0 0 #[saved, empty, saved] 1 empty
  IO.println s!"missing index: {partialBlock.have_}/{partialBlock.wanted}, complete {partialBlock.complete}"
  let (whole, _) ← RunBlock.fetchFrom port empty empty #[] 1 0 0 #[saved, saved] 1 empty
  IO.println s!"all present: {whole.have_}/{whole.wanted}, complete {whole.complete}"
