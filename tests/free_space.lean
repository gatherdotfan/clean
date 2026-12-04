import Sys

/-! Free disk space. statfs counts blocks in the fragment size `f_frsize`, not in `f_bsize`: on virtiofs
`f_bsize` is 256 times larger, and free space taken in it came out 256 times too high (more than the
whole disk), so the spool's minimum-free check never stopped saving. -/

def main : IO Unit := do
  IO.println s!"unit, virtiofs (bsize 1 MiB, frsize 4 KiB): {Sys.blockUnit 1048576 4096}"
  IO.println s!"unit, ext4 (both 4 KiB): {Sys.blockUnit 4096 4096}"
  IO.println s!"unit, no fragment size given: {Sys.blockUnit 4096 0}"
  Sys.mkdir "build"
  let (free, total) ← Sys.diskSpace "build"
  IO.println s!"the disk has a size: {total > 0}"
  IO.println s!"free is no more than the whole disk: {free <= total}"
  IO.println s!"freeSpace agrees: {(← Sys.freeSpace "build") == free}"
  let (f, t) ← Sys.diskSpace "build/no/such/path"
  IO.println s!"no such path: free {f} of {t}, freeSpace {← Sys.freeSpace "build/no/such/path"}"
