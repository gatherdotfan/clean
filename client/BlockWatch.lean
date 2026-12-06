import Sys

/-!
# Blocks noticed as they arrive

`leansol replay --live` finds the blocks saved in its directory by looking for each of the 256 slots after the
last one made final, on every pass of its loop, and sleeps 20 ms between passes when there is nothing to do. A
block that arrives meanwhile waits out the sleep (10 ms on average), and every pass opens up to 256 files that are
not there. With `--block-watch` the directory is watched (inotify): a pass reads only the files named as having
arrived since (`State.take`, `State.due`), and the wait between passes ends as soon as one arrives (`State.wait`).
The blocks found are the same files, read the same way (`RunReplay.savedBlock`); only when they are found changes.

Every second, and whenever the kernel says it dropped events, a pass looks for all 256 slots as before
(`State.all`): a file the watch did not name (one written where it is, not renamed into place, before the watch
began, or while events were dropped) is found as it is without the watch, at most a second later. A slot named
beyond the 256 is kept until it is in reach, so a block saved far ahead is read once it is.
-/

namespace BlockWatch

structure State where
  /-- the inotify descriptor (`Sys.watchInit`); 0 when not watching -/
  fd : UInt64
  /-- slots of block files named since, not read yet -/
  named : Array UInt64
  /-- when every slot was last looked for (`Sys.monoMs`); 0 for never -/
  lookedAll : UInt64
  /-- the kernel dropped events: every slot is looked for at the next pass -/
  lost : Bool
  deriving Inhabited

/-- Not watching: every pass looks for every slot. -/
def off : State := ⟨0, Array.emptyWithCapacity 0, 0, false⟩

def State.on (w : State) : Bool := w.fd != 0

/-- Watches `dir`; `off` if it cannot be watched. -/
def start (dir : String) : IO State := do
  let fd ← Sys.watchInit
  if Sys.isErr fd then
    return off
  if !(← Sys.watchDir fd dir) then
    Sys.close fd
    return off
  return { off with fd := fd }

/-- The slot a block file's name gives (`SLOT.block`, the slot in decimal), or none. -/
def slotOf (name : ByteArray) : Option UInt64 := Id.run do
  let suffix := ".block".toUTF8
  if name.size <= suffix.size || name.size > suffix.size + 20 then
    return none
  let digits := name.size - suffix.size
  if name.extract digits name.size != suffix then
    return none
  let mut slot : UInt64 := 0
  for k in [0:digits] do
    let c := if h : k < name.size then name[k] else 0
    if c < 48 || c > 57 then
      return none
    slot := 10 * slot + (c - 48).toUInt64
  return some slot

/-- Takes in what the watch has told of since: the slots of the block files named, after `final` and not already
noted. -/
def State.take (w : State) (final : UInt64) : IO State := do
  if !w.on then
    return w
  let (names, lost) ← Sys.watched w.fd
  let mut named : Array UInt64 := Array.emptyWithCapacity (w.named.size + names.size)
  for s in w.named do
    if s > final then
      named := named.push s
  for n in names do
    match slotOf n with
    | none => pure ()
    | some s =>
      let mut noted := false
      for x in named do
        if x == s then
          noted := true
      if s > final && !noted then
        named := named.push s
  return { w with named := named, lost := w.lost || lost }

/-- Whether this pass looks for every slot: not watching; the first pass; events dropped; or a second since every
slot was last looked for. -/
def State.all (w : State) (now : UInt64) : Bool :=
  !w.on || w.lookedAll == 0 || w.lost || now - w.lookedAll >= 1000

/-- After a pass that looked for every slot up to `final + reach`: the slots named up to there are not needed. -/
def State.lookedFor (w : State) (now final reach : UInt64) : State := Id.run do
  let mut named : Array UInt64 := Array.emptyWithCapacity w.named.size
  for s in w.named do
    if s > final + reach then
      named := named.push s
  return { w with named := named, lookedAll := now, lost := false }

/-- The slots named up to `final + reach`, in the order named, taken out; those beyond kept. -/
def State.due (w : State) (final reach : UInt64) : State × Array UInt64 := Id.run do
  let mut due : Array UInt64 := Array.emptyWithCapacity w.named.size
  let mut rest : Array UInt64 := Array.emptyWithCapacity w.named.size
  for s in w.named do
    if s > final && s <= final + reach then
      due := due.push s
    else if s > final then
      rest := rest.push s
  return ({ w with named := rest }, due)

/-- The slots whose files this pass reads, after the block made final at `final`: those named since (`take`,
`due`), or every one up to `final + reach` (`all`); and whether it is every one. -/
def State.next (w0 : State) (final reach : UInt64) : IO (State × Array UInt64 × Bool) := do
  let w ← w0.take final
  let now ← Sys.monoMs
  if w.all now then
    let mut looks : Array UInt64 := Array.emptyWithCapacity reach.toNat
    for s in [1:reach.toNat + 1] do
      looks := looks.push (final + s.toUInt64)
    return (w.lookedFor now final reach, looks, true)
  let (rest, due) := w.due final reach
  return (rest, due, false)

/-- With --timing: says how long after its file was written the block for `slot` was found, and how. -/
def sayFound (dir : String) (slot : UInt64) (watching every : Bool) : IO Unit := do
  let written ← Sys.writtenMs s!"{dir}/{slot}.block"
  let now ← Sys.nowMs
  let how := if !watching then "looked for" else if every then "looked for with the others (each second)" else "named by the watch"
  IO.println s!"timing: slot {slot}: found {if written != 0 && now >= written then now - written else 0} ms after its file was written, {how}"

/-- Waits up to `ms` for a file to arrive (returns at once if one has, not yet taken). -/
def State.wait (w : State) (ms : UInt64) : IO Unit := do
  let _ ← Sys.waitReadable w.fd ms
  pure ()

end BlockWatch
