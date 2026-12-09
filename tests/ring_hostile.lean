import Ipc

/-! A ring someone else can write (`Ipc.Ring.openFile`, a file in /dev/shm) may hold a message `push` never
writes: one whose length does not fit a slot. `pop` read that length and copied that many bytes out of the slot
(past the mapping, or into an allocation of 2^63 bytes); now it skips such a message, counts it, and takes the
next. And `openFile` refuses a symbolic link and a file that is not this user's own regular file. -/

/-- Writes a message with length word `n` straight into the ring's next slot and publishes it, as a hostile
writer of the ring's file could. -/
def plant (r : Ipc.Ring) (tag n : UInt64) : IO Unit := do
  let h ← Mem.load64 r.base
  let slot := r.base + 4096 + (h &&& r.mask) * r.slotSize
  Mem.store64 slot n
  Mem.store64 (slot + 8) tag
  let _ ← Mem.xadd64 r.base 1

def describe (m : Option Ipc.Msg) : String :=
  match m with
  | some msg => s!"tag {msg.tag}, {msg.data.size} bytes"
  | none => "none"

def bytes (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    b := b.push i.toUInt8
  return b

def present (path : String) : IO Bool := do
  let fd ← Sys.openFile path 0
  if Sys.isErr fd then
    return false
  Sys.close fd
  return true

def symlink (target link : String) : IO Bool := do
  let t := target.toUTF8.push 0
  let l := link.toUTF8.push 0
  return !Sys.isErr (← Sys.syscall 88 (Unsafe.addr t + 24) (Unsafe.addr l + 24) 0 0 0 0)

def main : IO Unit := do
  let w ← Ipc.Waiter.create
  -- 8 slots of 64 bytes: a message of up to 48 bytes fits
  let r ← Ipc.Ring.create 8 64 w
  let _ ← r.push 1 (bytes 5)
  plant r 2 64
  plant r 3 0x8000000000000000
  -- (a length that wraps around when 16 is added)
  plant r 4 0xFFFFFFFFFFFFFFF8
  let _ ← r.push 5 (bytes 48)
  IO.println s!"queued: {← r.depth}"
  IO.println s!"first: {describe (← r.pop)}"
  IO.println s!"next, past three malformed: {describe (← r.pop)}"
  IO.println s!"then: {describe (← r.pop)}, empty {← r.isEmpty}, malformed {← r.malformed}, dropped {← r.dropped}"
  -- a malformed message last: none, and the ring is empty after it (no waiter is left thinking otherwise)
  plant r 6 49
  IO.println s!"a malformed message alone: {describe (← r.pop)}, empty {← r.isEmpty}, malformed {← r.malformed}"
  plant r 7 65
  let byRecv ← r.recv 1
  plant r 8 1000
  let byWait ← r.waitPop 100 1
  IO.println s!"by recv: {describe byRecv}; by waitPop: {describe byWait}, empty {← r.isEmpty}, malformed {← r.malformed}"
  -- slots taken by malformed messages are free again: the ring fills to 8
  let mut pushed := 0
  for i in [0:10] do
    if (← r.push (100 + i).toUInt64 (bytes 1)) then
      pushed := pushed + 1
  IO.println s!"pushed after: {pushed} of 10, dropped {← r.dropped}"
  let mut got := 0
  for _ in [0:10] do
    if (← r.pop).isSome then
      got := got + 1
  IO.println s!"popped: {got}"
  -- a head written to run far ahead of the tail, every slot malformed: pop gives up after a ring's worth
  for i in [0:8] do
    Mem.store64 (r.base + 4096 + i.toUInt64 * 64) 0xFFFF
  Mem.store64 r.base ((← Mem.load64 (r.base + 64)) + 0x100000000)
  let before ← r.malformed
  IO.println s!"a head far ahead: {describe (← r.pop)}, skipped {(← r.malformed) - before}"

  -- openFile: a file of this user's opens; a symbolic link (to it, or to nothing) does not, and makes nothing
  let dir := "build/tests/ring_hostile.d"
  Sys.mkdir "build/tests"
  Sys.mkdir dir
  let file := s!"{dir}/ring"
  let link := s!"{dir}/link"
  let dangling := s!"{dir}/dangling"
  let target := s!"{dir}/made-through-link"
  for p in #[file, link, dangling, target] do
    Sys.unlink p
  let own ← Ipc.Ring.openFile file 8 64
  IO.println s!"own file: {own.isSome}"
  IO.println s!"links made: {(← symlink "ring" link) && (← symlink "made-through-link" dangling)}"
  IO.println s!"a link to it: {(← Ipc.Ring.openFile link 8 64).isSome}"
  IO.println s!"a link to nothing: {(← Ipc.Ring.openFile dangling 8 64).isSome}, made its target: {← present target}"
  -- not a regular file (and, unless this runs as root, not this user's): a character device
  IO.println s!"/dev/null: {(← Ipc.Ring.openFile "/dev/null" 8 64).isSome}"
  for p in #[file, link, dangling, target] do
    Sys.unlink p
  let d := dir.toUTF8.push 0
  let _ ← Sys.syscall 84 (Unsafe.addr d + 24) 0 0 0 0 0
