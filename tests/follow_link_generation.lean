import FollowTile

/-! A reader can finish work after a different block has reused the same table row.
A compare-and-swap with the first block's pending word must detect the new occupant. -/

def main : IO Unit := do
  let base ← Sys.mmapShared 65536
  let hash := Sha256.hash "link generation".toUTF8
  let first := { Block.failed "" with
    slot := 23, parentSlot := 22, blockhash := hash,
    firstChained := hash, firstCount := 1, firstHash := Entry.expectedWith hash 1 ByteArray.empty }
  let word := base + (first.slot % 256) * 256 + 8
  Follow.remember base first hash
  let pending ← Mem.load64 word
  Follow.remember base { first with slot := first.slot + 256, parentSlot := first.parentSlot + 256 } hash
  -- Probe with an identity CAS. It never writes a different value.
  let observed ← Mem.cas64 word pending pending
  IO.println s!"old pending word rejected after row reuse: {observed != pending}"
  Follow.remember base { first with slot := first.parentSlot + 256, parentSlot := first.parentSlot + 255 } hash
  let linked ← Follow.link base (first.slot + 256)
  let again ← Follow.link base (first.slot + 256)
  IO.println s!"new occupant linked once: {linked == 1 && again == 0}"
