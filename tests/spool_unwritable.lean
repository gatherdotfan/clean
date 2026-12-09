import FollowTile

/-! A follow tile saves each block it verifies in the spool (`--spool DIR`, `Follow.finish`) for
`leansol replay --live` to execute. When there is room on the disk but the file still cannot be written (a
permission, an I/O error, a full inode table, here a directory where the block goes), the block
is not saved; the node must not count that as if it were, nor say nothing.

The block is a real one of mainnet (`tests/blocks/mainnet-474319150.block`, its leader and 320 data
shreds). It is verified, and its saving fails; it must then be counted as not saved (`spoolSkipped`, or a
counter of failed writes of its own). Native only: it makes directories. -/

def main : IO Unit := do
  let file ← IO.FS.readBinFile "tests/blocks/mainnet-474319150.block"
  let leader := file.extract 8 40
  let mut shreds : Array ByteArray := Array.emptyWithCapacity 512
  for i in [0:(file.size - 104) / Shred.dataPayload] do
    shreds := shreds.push (file.extract (104 + Shred.dataPayload * i) (104 + Shred.dataPayload * (i + 1)))
  let slot := (Shred.parse (shreds[0]!)).slot
  let m ← Ipc.Metrics.create
  let seen ← Sys.mmapShared 65536
  -- a spool on a disk with room, where the block's file cannot be put (whatever its temporary file is called)
  let spool := s!"build/tests/spool_unwritable-{← Sys.getpid}"
  Sys.mkdir spool
  Sys.mkdir s!"{spool}/{slot}.block"
  let s : Follow.Slot := ⟨slot, leader, shreds, shreds.size.toUInt64, shreds.size - 1, Array.emptyWithCapacity 0,
    false, false, true, true, true, 0, 0, Block.Progress.none, 0, 0⟩
  let after ← Follow.finish m seen spool 0 s ByteArray.empty false
  let saved := (← Sys.readFile s!"{spool}/{slot}.block" 8).size != 0
  IO.println s!"the block verified: {after.done && (← m.get M.blocksOk) == 1}"
  IO.println s!"the block saved: {saved}"
  IO.println s!"a block not saved is counted as not saved: {saved || (← m.get M.spoolSkipped) != 0 || (← m.get M.spoolFailed) != 0}"
