import FollowTile

/-! A skipped slot window can put a child well ahead of its parent. The child is in the
shared table first. Completing the parent's real block should also check that child's link. -/

def main : IO Unit := do
  let file ← IO.FS.readBinFile "tests/blocks/mainnet-474319150.block"
  let shreds := Block.savedShreds file
  let slot := Block.slotOf shreds
  let hash := Block.lastHash shreds
  let root := Block.rootOf (shreds[shreds.size - 1]!)
  let child := { Block.failed "" with
    slot := slot + 12, parentSlot := slot, blockhash := hash,
    firstChained := root, firstCount := 1, firstHash := Entry.expectedWith hash 1 ByteArray.empty }
  let seen ← Sys.mmapShared 65536
  let metrics ← Ipc.Metrics.create
  Follow.remember seen child root
  IO.println s!"waiting for parent: {(← Follow.link seen child.slot) == 0}"
  let parent := { Follow.newSlot ByteArray.empty slot 0 with
    leader := file.extract 8 40,
    data := shreds, count := shreds.size.toUInt64, last := shreds.size - 1, unchecked := true }
  let _ ← Follow.finish metrics seen "" 0 parent ByteArray.empty false
  IO.println s!"verified parents: {← metrics.get M.blocksOk}, linked children: {← metrics.get M.blocksLinked}"
  IO.println s!"outstanding link: {← Follow.link seen child.slot}"
