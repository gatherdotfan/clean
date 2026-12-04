import Sys

/-! Two processes save the same slot's block in the same directory: a follow tile of the node
(`Follow.finish`, into `--spool DIR`) and a fetcher of `leansol replay --live` (`fetcher`, into
`--blocks DIR`, the same directory in every setup this repository ships). Both save with
`Sys.writeFileMode s!"{dir}/{slot}.block"`, which writes a temporary file and renames it over the block
(until 4a61472 `{slot}.block.tmp`: the same temporary file for both). A fetcher may start on a slot just
before the node's copy arrives, so the two can write at once.

Here two processes each save their copy of slot 7's block 300 times, as those two would, while a third reads
the block over and over, as `replay` reads it (`savedBlock`). Every read must find one copy whole, every
save must succeed, as each would if it were alone. Native only: it forks. -/

def size : Nat := 2097152

def copyOf (v : UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity size
  for _ in [0:size] do
    b := b.push v
  return b

/-- Whether `b` is `size` bytes, all of them `v`. -/
def whole (b : ByteArray) (v : UInt8) : Bool := Id.run do
  if b.size != size then
    return false
  for h : i in [0:b.size] do
    if b[i] != v then
      return false
  return true

/-- Waits for child `pid`; its exit code. -/
def waitFor (pid : UInt64) : IO UInt64 := do
  let st := Sys.scratch 8
  let p := Unsafe.addr st
  Mem.store64 (p + 24) 0
  let _ ← Sys.syscall 61 pid (p + 24) 0 0 0 0
  return ((← Mem.load64 (p + 24)) >>> 8) &&& 0xFF

/-- A writer: saves its copy `times` times; exits with how many saves failed (at most 255). -/
def writer (path : String) (v : UInt8) (times : Nat) : IO Unit := do
  let data := copyOf v
  let mut failed : UInt64 := 0
  for _ in [0:times] do
    if !(← Sys.writeFileMode path data 0x1a4) then
      failed := failed + 1
  Sys.exit (min failed 255)

/-- One round: `writers` processes (1 or 2) each save their copy of the block at `path` 300 times while this
one reads it, until they are done (at most 120 s). Whether they were done, every save succeeded, and every
read found one copy whole. -/
def round (path : String) (writers : Nat) : IO (Bool × Bool × Bool) := do
  -- (a copy there to begin with, as the first of the two saved)
  let _ ← Sys.writeFileMode path (copyOf 0x41) 0x1a4
  let a ← Sys.fork
  if a == 0 then
    Sys.dieWithParent
    writer path 0x41 300
  let b ← if writers < 2 then pure (0 : UInt64) else Sys.fork
  if writers >= 2 && b == 0 then
    Sys.dieWithParent
    writer path 0x42 300
  let start ← Sys.monoMs
  let mut reads := 0
  let mut torn := 0
  let mut doneA := false
  let mut doneB := writers < 2
  let mut failedA : UInt64 := 0
  let mut failedB : UInt64 := 0
  let st := Sys.scratch 8
  let p := Unsafe.addr st
  while (!doneA || !doneB) && (← Sys.monoMs) - start < 120000 do
    let got ← Sys.readFile path (2 * size)
    reads := reads + 1
    if !(whole got 0x41 || whole got 0x42) then
      torn := torn + 1
    -- (WNOHANG on each)
    if !doneA then
      Mem.store64 (p + 24) 0
      if (← Sys.syscall 61 a (p + 24) 1 0 0 0) == a then
        doneA := true
        failedA := ((← Mem.load64 (p + 24)) >>> 8) &&& 0xFF
    if !doneB then
      Mem.store64 (p + 24) 0
      if (← Sys.syscall 61 b (p + 24) 1 0 0 0) == b then
        doneB := true
        failedB := ((← Mem.load64 (p + 24)) >>> 8) &&& 0xFF
  if !doneA then
    Sys.kill a 9
    let _ ← waitFor a
  if !doneB then
    Sys.kill b 9
    let _ ← waitFor b
  IO.eprintln s!"{writers} writer(s): reads {reads}, torn {torn}, failed saves {failedA} and {failedB}"
  return (doneA && doneB, failedA == 0 && failedB == 0, torn == 0)

def main : IO Unit := do
  let dir := s!"build/tests/spool_writers-{← Sys.getpid}"
  Sys.mkdir dir
  -- one alone, as a check on the reading: every read is whole
  let (done1, saved1, whole1) ← round s!"{dir}/6.block" 1
  IO.println s!"one process saves slot 6's block 300 times: done: {done1}"
  IO.println s!"  every save succeeded: {saved1}"
  IO.println s!"  every read found one copy whole: {whole1}"
  let (done2, saved2, whole2) ← round s!"{dir}/7.block" 2
  IO.println s!"two processes save slot 7's block at once, 300 times each: both done: {done2}"
  IO.println s!"  every save succeeded: {saved2}"
  IO.println s!"  every read found one copy whole: {whole2}"
