/-!
# The spool's disk

The follow tiles save every block they verify in the spool (`--spool DIR`), for `leansol replay --live` to
execute, which deletes each block once it is executed. A block is saved only while the spool's disk keeps
some room free. The accounts store usually lives on the same disk and grows, and the node must not be the
one that fills it. When there is not enough room, replay fetches the blocks it lacks from validators
itself, which is slower.

That room was a fixed 40 GB, and when the disk had less, blocks were dropped without a word. On a small
machine (a test VM, say) not one block was ever saved, and nothing said why. Now the room is
`--spool-min-free GB` (40 by default, for a mainnet machine whose accounts store grows), and the node says
when it stops saving blocks and when it starts again. It also counts the blocks it did not save.
-/

namespace Spool

/-- The free space kept on the spool's disk unless `--spool-min-free` says otherwise: 40 GB. -/
def defaultMinFree : UInt64 := 40000000000

/-- A size in bytes, in GB with one decimal. -/
def gb (b : UInt64) : String :=
  let tenths := b / 100000000
  s!"{tenths / 10}.{tenths % 10} GB"

/-- Whether a block is saved, given the bytes free on the spool's disk (0 when that cannot be told) and
the least to keep free. -/
def saves (free minFree : UInt64) : Bool := free > minFree

/-- What to say when saving stops (`saving` false) or starts again (true). -/
def says (dir : String) (saving : Bool) (free minFree : UInt64) : String :=
  if saving then
    s!"leansol: saving verified blocks in {dir} again: {gb free} free, more than the {gb minFree} kept free (--spool-min-free)"
  else
    s!"leansol: not saving verified blocks in {dir}: {if free == 0 then "its free space cannot be told" else s!"only {gb free} free"}, and {gb minFree} is kept free (--spool-min-free); `leansol replay --live` fetches the blocks it lacks from validators instead, which is slower"

/-- The state shared by the follow tiles: 0 while blocks are saved, 1 while they are not. The tile that
sees the change says it, once (`Spool.says`); the others find the state already changed. Returns whether
to save, and the new state if it changed. -/
def step (state free minFree : UInt64) : Bool × Option UInt64 :=
  let ok := saves free minFree
  let now : UInt64 := if ok then 0 else 1
  (ok, if now == state then none else some now)

end Spool
