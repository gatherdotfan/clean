import RunReplay

/-! What a save does with a block it passes under `replay --keep-blocks DIR` (`RunReplay.dropBlock`): the block
leaves the spool for DIR. With `ARCHIVE=1`, `deploy/ec2/step2-follow.sh` hard-links each spool block into DIR
as it arrives (`keep_blocks`), so DIR often holds the block already, as another name of the same file; a rename
between two names of one file does nothing (rename(2)), and the spool's name stayed, one more file each block
for the watcher to go through at every sample. Here:
- a block DIR does not hold yet is moved there;
- a block DIR holds as a hard link: only DIR's name is left, with the block's bytes;
- a block that cannot be moved (DIR missing) stays in the spool.
Native only: links and renames files. -/

def dir : String := "build/tests/drop_block_keep.d"

/-- link(2), as `cp -al` makes the archive's name for a spool block. -/
def link (src dst : String) : IO Bool := do
  let s := src.toUTF8.push 0
  let d := dst.toUTF8.push 0
  return !(Sys.isErr (← Sys.syscall 86 (Unsafe.addr s + 24) (Unsafe.addr d + 24) 0 0 0 0))

def there (path : String) : IO Bool := do
  let (why, _) ← Sys.sizeOrWhy path
  return why == 0

def main : IO Unit := do
  Sys.mkdir dir
  Sys.mkdir s!"{dir}/spool"
  Sys.mkdir s!"{dir}/archive"
  for slot in [41:44] do
    Sys.unlink s!"{dir}/spool/{slot}.block"
    Sys.unlink s!"{dir}/archive/{slot}.block"
    let _ ← Sys.writeFileAtomic s!"{dir}/spool/{slot}.block" s!"block {slot}".toUTF8
  -- 41: not in the archive yet
  RunReplay.dropBlock s!"{dir}/spool" s!"{dir}/archive" 41
  IO.println s!"41, not kept yet: in the spool {← there s!"{dir}/spool/41.block"}, in the archive {← there s!"{dir}/archive/41.block"}"
  -- 42: kept already, as a hard link
  IO.println s!"42 linked into the archive: {← link s!"{dir}/spool/42.block" s!"{dir}/archive/42.block"}"
  RunReplay.dropBlock s!"{dir}/spool" s!"{dir}/archive" 42
  let kept := String.fromUTF8! (← Sys.readFile s!"{dir}/archive/42.block" 100)
  IO.println s!"42, kept as a link: in the spool {← there s!"{dir}/spool/42.block"}, in the archive {← there s!"{dir}/archive/42.block"} ('{kept}')"
  -- 43: the archive is not there: the block stays
  RunReplay.dropBlock s!"{dir}/spool" s!"{dir}/nowhere" 43
  IO.println s!"43, no archive to move it to: in the spool {← there s!"{dir}/spool/43.block"}"
