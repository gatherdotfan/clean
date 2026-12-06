import Rt

/-!
# Linux, directly

Typed wrappers around the raw `syscall` instruction: files, sockets,
processes, shared memory, futexes, clocks. There is no libc between this
file and the kernel; the numbers below are the x86-64 Linux syscall table.

Buffers handed to the kernel are ordinary `ByteArray`s. `Unsafe.addr` gives
the address of the array object; its bytes start 24 bytes in (after the
reference count, size and capacity words).
-/

namespace Unsafe

/-- Address of the heap object behind `b`. Valid while `b` is alive. -/
@[extern "leanc_ptr"] opaque addr (b : @& ByteArray) : UInt64

/-- Address of the heap object behind an array of words; its elements start 24 bytes in. -/
@[extern "leanc_ptr"] opaque arrayAddr (a : @& Array UInt64) : UInt64

/-- Reinterprets a runtime string object (as returned by `Rt.argv`) as a `String`. -/
@[extern "leanc_ofptr"] opaque stringOfAddr (p : UInt64) : String

end Unsafe

namespace Sys

/-- Linux reports errors as `-errno`, i.e. the top 4095 values of the word. -/
def isErr (r : UInt64) : Bool := r > 0xFFFFFFFFFFFFF000

def errno (r : UInt64) : UInt64 := 0 - r

/-- A zero-filled scratch buffer with `n` bytes of capacity for the kernel to write into. -/
def scratch (n : Nat) : ByteArray := ByteArray.emptyWithCapacity n

/-- Sets the length of a buffer after the kernel filled `n` bytes of it. -/
def setSize (buf : ByteArray) (n : UInt64) : IO ByteArray := do
  let p := Unsafe.addr buf
  Mem.store64 (p + 8) n
  return buf

-- -------------------------------------------------------------------- files

def close (fd : UInt64) : IO Unit := do
  let _ ← syscall 3 fd 0 0 0 0 0
  pure ()

def write (fd : UInt64) (data : ByteArray) : IO UInt64 := do
  let p := Unsafe.addr data
  syscall 1 fd (p + 24) data.size.toUInt64 0 0 0

/-- Reads up to `max` bytes. Returns an empty array on error or end of file. -/
def read (fd : UInt64) (max : Nat) : IO ByteArray := do
  let buf := scratch max
  let p := Unsafe.addr buf
  let r ← syscall 0 fd (p + 24) max.toUInt64 0 0 0
  if isErr r then
    return ByteArray.empty
  setSize buf r

/-- How much room to read the file open at `fd` into, when at most `max` bytes are wanted: what it holds
now and one byte more (so that a file longer than it was still shows as longer), or `max` if that is less,
or if the file does not say its size (one in /proc says 0, as an empty file does). A buffer of `max` bytes
for every read would be a mapping of that size each time, given back when the bytes are: a block file is
read with up to 128 MiB allowed, a few times for every block, and qemu-user keeps what it noted of every
range ever mapped, so a replay under it grew by almost a megabyte a block. -/
def roomFor (fd : UInt64) (max : Nat) : IO Nat := do
  let st := scratch 144
  let r ← syscall 5 fd (Unsafe.addr st + 24) 0 0 0 0
  if isErr r then
    return max
  let size ← Mem.load64 (Unsafe.addr st + 24 + 48)
  return if size == 0 || size >= max.toUInt64 || size >= 0x4000000000000000 then max else (size + 1).toNat

/-- How many bytes `buf` has room for (its capacity word), whatever was asked for when it was made. -/
def capacityOf (buf : @& ByteArray) : IO UInt64 := Mem.load64 (Unsafe.addr buf + 16)

/-- The first `got` bytes of `buf` in a new array with room for `room` bytes: made here, and copied into
with the bytes' own length, so that the room is what was asked for (an append might make only as much
as the bytes need). -/
def grownTo (buf : ByteArray) (got : UInt64) (room : Nat) : IO ByteArray := do
  let bigger := scratch room
  if (← capacityOf buf) < got || (← capacityOf bigger) < got then
    return bigger
  Mem.copy (Unsafe.addr bigger + 24) (Unsafe.addr buf + 24) got
  setSize bigger got

/-- Bytes already read from an open file and the errno that ended the read, or zero. -/
structure FileRead where
  why : UInt64
  data : ByteArray

/-- Reads until EOF or the byte limit, retrying EINTR. A read error carries its errno and the
bytes already read. The buffer starts at the reported size and grows only as needed. -/
def readChunks (fd : UInt64) (room0 max : Nat) : IO FileRead := do
  let mut room := if room0 == 0 || room0 > max then max else room0
  let mut buf := scratch room
  let total := max.toUInt64
  let mut got : UInt64 := 0
  let mut why : UInt64 := 0
  let mut more := true
  while more && got < total do
    let mut cap ← capacityOf buf
    if got >= cap then
      room := if room < max / 2 then room * 2 else max
      buf ← grownTo buf got room
      cap ← capacityOf buf
    let upto := if cap < total then cap else total
    if got >= upto then
      -- (no more room could be had: ENOMEM)
      return ⟨12, ByteArray.empty⟩
    else
      let r ← syscall 0 fd (Unsafe.addr buf + 24 + got) (upto - got) 0 0 0
      if isErr r then
        if errno r != 4 then
          why := errno r
          more := false
      else if r == 0 then
        more := false
      else
        got := got + r
  return ⟨why, ← setSize buf got⟩

/-- A read error invalidates the whole result for callers that ask for its errno. -/
def readAllFrom (fd : UInt64) (room max : Nat) : IO (UInt64 × ByteArray) := do
  let result ← readChunks fd room max
  return (result.why, if result.why == 0 then result.data else ByteArray.empty)

/-- Reads a whole (small) file that should be there, telling apart why it could not be: `(0, bytes)`
when read to its end (of a file longer than `max` bytes, the first `max`), `(2, empty)` when there is no
such file (ENOENT), and `(errno, empty)` when there is one that cannot be opened or read (a directory,
EISDIR, among them). A read may give fewer bytes than asked for without the file having ended (a pipe, a
file in /proc, a signal): it reads again until one gives none, or `max` bytes are in; one cut short by a
signal (EINTR) is tried again. The bytes are read into room for what the file holds (`roomFor`), made
larger, up to `max`, if it turns out to hold more (`readAllFrom`). -/
def readFileOrWhy (path : String) (max : Nat) : IO (UInt64 × ByteArray) := do
  let cpath := path.toUTF8.push 0
  let fd ← syscall 2 (Unsafe.addr cpath + 24) 0 0 0 0 0
  if isErr fd then
    return (errno fd, ByteArray.empty)
  let result ← readAllFrom fd (← roomFor fd max) max
  close fd
  return result

/-- Reads up to `max` bytes on a file already open. On a read error, keeps the prefix read so far. -/
def readFrom (fd : UInt64) (room max : Nat) : IO ByteArray := do
  let result ← readChunks fd room max
  return result.data

/-- Reads a whole (small) file, at most `max` bytes of it, into room for what it holds (`roomFor`,
`readFrom`). Returns an empty array if it cannot be opened. -/
def readFile (path : String) (max : Nat) : IO ByteArray := do
  let cpath := path.toUTF8.push 0
  let p := Unsafe.addr cpath
  let fd ← syscall 2 (p + 24) 0 0 0 0 0
  if isErr fd then
    return ByteArray.empty
  let data ← readFrom fd (← roomFor fd max) max
  close fd
  return data

/-- The PID in an exact NAME.PID.tmp staging name, or zero for another entry. -/
private def identityTempPid (name stem : ByteArray) : UInt64 := Id.run do
  let stop := name.size - 4
  if stop <= stem.size || stop - stem.size > 10 || name.extract 0 stem.size != stem ||
      name.extract stop name.size != ".tmp".toUTF8 then
    return 0
  let mut pid : UInt64 := 0
  for i in [stem.size:stop] do
    if h : i < name.size then
      let c := name[i]
      if c < 48 || c > 57 || (i == stem.size && c == 48) then return 0
      pid := pid * 10 + (c - 48).toUInt64
  return if pid <= 0x7fffffff then pid else 0

/-- At identity startup, remove unfinished staging files whose creator no longer exists.
Only this identity's exact temporary names qualify. A permission error probing a PID leaves it alone. -/
def cleanIdentityTemps (path : String) : IO Unit := do
  let bytes := path.toUTF8
  let mut start := 0
  for h : i in [0:bytes.size] do
    if bytes[i] == 47 then start := i + 1
  if start == bytes.size then return
  let parent := if start == 0 then ".".toUTF8 else bytes.extract 0 start
  let dir := parent.push 0
  let fd ← syscall 2 (Unsafe.addr dir + 24) 0x10000 0 0 0 0
  if isErr fd then return
  let stem := (bytes.extract start bytes.size).push 46
  let buf := scratch 4096
  let ptr := Unsafe.addr buf + 24
  repeat
    -- getdents64: each Linux record has a 16-bit length at +16 and a NUL-terminated name at +19.
    let used ← syscall 217 fd ptr 4096 0 0 0
    if isErr used && errno used == 4 then continue
    if used == 0 || isErr used then break
    let mut pos : UInt64 := 0
    while pos + 19 < used do
      let len ← Mem.load16 (ptr + pos + 16)
      if len < 20 || pos + len > used then break
      let addr := ptr + pos + 19
      let mut name := ByteArray.empty
      for j in [0:len.toNat - 19] do
        let c ← Mem.load8 (addr + j.toUInt64)
        if c == 0 then break
        name := name.push c.toUInt8
      let pid := identityTempPid name stem
      if pid != 0 then
        let check ← syscall 62 pid 0 0 0 0 0
        if isErr check && errno check == 3 then
          -- fstatat(AT_SYMLINK_NOFOLLOW): only our regular files can be abandoned keys.
          let stat := scratch 144
          let sp := Unsafe.addr stat + 24
          let r ← syscall 262 fd addr sp 0x100 0 0
          if !isErr r && (← Mem.load32 (sp + 24)) &&& 0xf000 == 0x8000 then
            if (← Mem.load32 (sp + 28)) == (← syscall 107 0 0 0 0 0 0) then
              let _ ← syscall 263 fd addr 0 0 0 0
      pos := pos + len
  close fd

/-- Puts `data` at `path` only if nothing is there, never replacing what is: the bytes go to a new
`path.PID.tmp` private to this process (opened with O_EXCL and O_NOFOLLOW, so with `mode` and not
through a link). They are synced to disk and then linked in at `path`,
which fails if a file has appeared there meanwhile. False if anything fails, with `path` untouched. -/
def createFileNew (path : String) (data : ByteArray) (mode : UInt64) : IO Bool := do
  let tmp := s!"{path}.{← syscall 39 0 0 0 0 0 0}.tmp".toUTF8.push 0
  let tp := Unsafe.addr tmp + 24
  let _ ← syscall 87 tp 0 0 0 0 0
  -- O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW
  let fd ← syscall 2 tp 0x200c1 mode 0 0 0
  if isErr fd then
    return false
  let p := Unsafe.addr data
  let total := data.size.toUInt64
  let mut off : UInt64 := 0
  let mut ok := true
  while ok && off < total do
    let r ← syscall 1 fd (p + 24 + off) (total - off) 0 0 0
    if isErr r || r == 0 then
      ok := false
    else
      off := off + r
  ok := ok && !(isErr (← syscall 74 fd 0 0 0 0 0))
  close fd
  let dst := path.toUTF8.push 0
  -- link, not rename: it fails if `path` exists
  ok := ok && !(isErr (← syscall 86 tp (Unsafe.addr dst + 24) 0 0 0 0))
  let _ ← syscall 87 tp 0 0 0 0 0
  return ok

/-- Reads a whole file for a record that safety rests on (what was voted, what was led), failing closed: `(true,
data)` with the file's bytes, `(true, empty)` if there is no file, and `(false, empty)` if it is there but
cannot be read whole: not opened for any reason but its absence, a read that fails, or more than `max` bytes. -/
def readFileStrict (path : String) (max : Nat) : IO (Bool × ByteArray) := do
  let cpath := path.toUTF8.push 0
  let p := Unsafe.addr cpath
  let fd ← syscall 2 (p + 24) 0 0 0 0 0
  if isErr fd then
    -- (ENOENT: there is none)
    return (errno fd == 2, ByteArray.empty)
  let mut data := ByteArray.empty
  let mut ok := true
  let mut going := true
  -- (until the end of the file: one read may return less than there is)
  while going do
    let buf := scratch 65536
    let r ← syscall 0 fd (Unsafe.addr buf + 24) 65536 0 0 0
    if isErr r then
      ok := false
      going := false
    else if r == 0 then
      going := false
    else
      data := data ++ (← setSize buf r)
      if data.size > max then
        ok := false
        going := false
  close fd
  return if ok then (true, data) else (false, ByteArray.empty)

/-- Replaces the file at `path` with `data`, atomically: the bytes go to a
temporary file next to it, which is then renamed over the target. Readers
see either the old contents or the new, never a partial write. The temporary
file is this process's own (`path.PID.tmp`), so processes that replace the same
file at once (a follow tile and a fetcher of `replay`, saving one block in the
spool) never write into each other's: the last to finish wins, with its whole
file. It is removed if anything fails. -/
def writeFileMode (path : String) (data : ByteArray) (mode : UInt64) : IO Bool := do
  -- (getpid)
  let tmp := s!"{path}.{← syscall 39 0 0 0 0 0 0}.tmp".toUTF8.push 0
  let tp := Unsafe.addr tmp
  -- O_WRONLY | O_CREAT | O_TRUNC
  let fd ← syscall 2 (tp + 24) 0x241 mode 0 0 0
  if isErr fd then
    return false
  let p := Unsafe.addr data
  let total := data.size.toUInt64
  let mut off : UInt64 := 0
  while off < total do
    let r ← syscall 1 fd (p + 24 + off) (total - off) 0 0 0
    if isErr r || r == 0 then
      close fd
      let _ ← syscall 87 (tp + 24) 0 0 0 0 0
      return false
    off := off + r
  close fd
  let dst := path.toUTF8.push 0
  let dp := Unsafe.addr dst
  let r ← syscall 82 (tp + 24) (dp + 24) 0 0 0 0
  if isErr r then
    let _ ← syscall 87 (tp + 24) 0 0 0 0 0
    return false
  return true

/-- `writeFileMode` with the usual permissions for a public file (0644). -/
def writeFileAtomic (path : String) (data : ByteArray) : IO Bool := writeFileMode path data 0x1a4

/-- Replaces the file at `path` (in directory `dir`) as `writeFileAtomic` does, and returns only once the
bytes and the new name are on the disk (fsync of the file, then of the directory), so that what it
wrote survives the machine stopping at any moment after. -/
def writeFileDurable (path dir : String) (data : ByteArray) : IO Bool := do
  let tmp := (path ++ ".tmp").toUTF8.push 0
  let fd ← syscall 2 (Unsafe.addr tmp + 24) 0x241 0x1a4 0 0 0
  if isErr fd then
    return false
  let p := Unsafe.addr data
  let mut off : UInt64 := 0
  let mut ok := true
  while ok && off < data.size.toUInt64 do
    let r ← syscall 1 fd (p + 24 + off) (data.size.toUInt64 - off) 0 0 0
    ok := !(isErr r) && r != 0
    off := off + (if ok then r else 0)
  ok := ok && !(isErr (← syscall 74 fd 0 0 0 0 0))
  close fd
  let dst := path.toUTF8.push 0
  if !ok || isErr (← syscall 82 (Unsafe.addr tmp + 24) (Unsafe.addr dst + 24) 0 0 0 0) then
    return false
  -- O_RDONLY | O_DIRECTORY
  let cdir := dir.toUTF8.push 0
  let d ← syscall 2 (Unsafe.addr cdir + 24) 0x10000 0 0 0 0
  if isErr d then
    return false
  let r ← syscall 74 d 0 0 0 0 0
  close d
  return !(isErr r)

/-- True when `fd` is a terminal (TCGETS succeeds). -/
def isTty (fd : UInt64) : IO Bool := do
  let buf := scratch 64
  let p := Unsafe.addr buf
  let r ← syscall 16 fd 0x5401 (p + 24) 0 0 0
  return !(isErr r)

-- ------------------------------------------------------------------- clocks

/-- The address of the function the kernel's vDSO gives as `name` (its bytes, without the 0 that ends
them), or 0. The vDSO is an ELF image the kernel maps into every process (`AT_SYSINFO_EHDR` in the
auxiliary vector, which follows the arguments and the environment on the first stack). Its symbols are
found through its dynamic segment, as the kernel's own example does (tools/testing/selftests/vDSO/
parse_vdso.c). Every walk is bounded: anything unexpected gives 0. -/
def vdsoSymbol (name : ByteArray) : IO UInt64 := do
  let sp ← Mem.load64 Rt.bss
  let argc ← Mem.load64 sp
  -- (past the arguments and their 0, then past the environment and its 0)
  let mut p := sp + 8 * (argc + 2)
  for _ in [0:1000000] do
    if (← Mem.load64 p) == 0 then
      break
    p := p + 8
  p := p + 8
  let mut base : UInt64 := 0
  for _ in [0:256] do
    let kind ← Mem.load64 p
    if kind == 0 then
      break
    if kind == 33 then
      base ← Mem.load64 (p + 8)
    p := p + 16
  -- an ELF image of 64-bit words
  if base == 0 || (← Mem.load32 base) != 0x464C457F || (← Mem.load8 (base + 4)) != 2 then
    return 0
  let phoff ← Mem.load64 (base + 0x20)
  let phsize ← Mem.load16 (base + 0x36)
  let phnum ← Mem.load16 (base + 0x38)
  -- the first segment loaded says where its addresses are (`bias`); the dynamic segment where its tables are
  let mut bias : UInt64 := 0
  let mut loaded := false
  let mut dynamic : UInt64 := 0
  for i in [0:(min phnum 64).toNat] do
    let ph := base + phoff + i.toUInt64 * phsize
    let kind ← Mem.load32 ph
    if kind == 1 && !loaded then
      bias := base + (← Mem.load64 (ph + 8)) - (← Mem.load64 (ph + 0x10))
      loaded := true
    if kind == 2 then
      dynamic ← Mem.load64 (ph + 0x10)
  if !loaded || dynamic == 0 then
    return 0
  let mut d := bias + dynamic
  let mut hash : UInt64 := 0
  let mut strings : UInt64 := 0
  let mut symbols : UInt64 := 0
  for _ in [0:256] do
    let tag ← Mem.load64 d
    if tag == 0 then
      break
    let value ← Mem.load64 (d + 8)
    if tag == 4 then
      hash := bias + value
    if tag == 5 then
      strings := bias + value
    if tag == 6 then
      symbols := bias + value
    d := d + 16
  if hash == 0 || strings == 0 || symbols == 0 then
    return 0
  -- (the hash table's second word is how many symbols there are)
  let count ← Mem.load32 (hash + 4)
  for k in [0:(min count 4096).toNat] do
    let sym := symbols + 24 * k.toUInt64
    let info ← Mem.load8 (sym + 4)
    -- a function, global or weak, defined here
    if info &&& 15 == 2 && (info >>> 4 == 1 || info >>> 4 == 2) && (← Mem.load16 (sym + 6)) != 0 then
      let at_ := strings + (← Mem.load32 sym)
      let mut same := (← Mem.load8 (at_ + name.size.toUInt64)) == 0
      for h : j in [0:name.size] do
        if same && (← Mem.load8 (at_ + j.toUInt64)) != (name[j]'h.upper).toUInt64 then
          same := false
      if same then
        return bias + (← Mem.load64 (sym + 8))
  return 0

/-- Whether a tracer follows this process (`TracerPid` in /proc/self/status is not 0): a debugger, `strace`,
or the tracer the clock tests run the client under (tests/clock_back.py). False if that cannot be read. -/
def traced : IO Bool := do
  let s ← readFile "/proc/self/status" 4096
  let p := Unsafe.addr s + 24
  let pat := "TracerPid:".toUTF8
  let n := s.size.toUInt64
  let mut i : UInt64 := 0
  for _ in [0:s.size] do
    if i + pat.size.toUInt64 >= n then
      break
    let mut same := true
    for h : j in [0:pat.size] do
      if same && (← Mem.load8 (p + i + j.toUInt64)) != (pat[j]'h.upper).toUInt64 then
        same := false
    if same then
      -- (the number after it, past tabs and spaces: anything but 0 is a tracer's process)
      let mut k := i + pat.size.toUInt64
      for _ in [0:16] do
        if k < n then
          let c ← Mem.load8 (p + k)
          if c == 9 || c == 32 then
            k := k + 1
      return k < n && (← Mem.load8 (p + k)) != 48
    i := i + 1
  return false

/-- The vDSO's `clock_gettime` (0 if there is none to use). It is looked for at the first reading and kept in
the runtime's page (`Rt.vdsoClock`) for this process and those it forks. It is used only if a reading of the
monotonic clock by it falls between two by the system call. A reading through it makes no system call:
about 45 ns, against 165 ns for the system call on the dev box. A traced process does not use it: a tracer
sees only system calls, and the clock tests set the wall clock back at each `clock_gettime` they see. -/
def vdsoClock : IO UInt64 := do
  let kept ← Mem.load64 Rt.vdsoClock
  if kept != 0 then
    return if kept == 1 then 0 else kept
  let followed ← traced
  let f ← if followed then pure (0 : UInt64) else vdsoSymbol "__vdso_clock_gettime".toUTF8
  let mut usable := false
  if f != 0 then
    let ts := scratch 48
    let p := Unsafe.addr ts + 24
    let _ ← syscall 228 1 p 0 0 0 0
    let r ← Mem.call f 1 (p + 16) 0
    let _ ← syscall 228 1 (p + 32) 0 0 0 0
    let a := (← Mem.load64 p) * 1000000000 + (← Mem.load64 (p + 8))
    let b := (← Mem.load64 (p + 16)) * 1000000000 + (← Mem.load64 (p + 24))
    let c := (← Mem.load64 (p + 32)) * 1000000000 + (← Mem.load64 (p + 40))
    usable := r &&& 0xFFFFFFFF == 0 && a <= b && b <= c
  Mem.store64 Rt.vdsoClock (if usable then f else 1)
  return if usable then f else 0

/-- Reads clock `id` (0 the wall clock, 1 the monotonic one) into the 16 bytes at `p` (seconds, then
nanoseconds): through the vDSO if it can (`vdsoClock`), else by the system call. Both read the same clock. -/
def readClock (id p : UInt64) : IO Unit := do
  let f ← vdsoClock
  if f != 0 then
    let r ← Mem.call f id p 0
    if r &&& 0xFFFFFFFF == 0 then
      return
  let _ ← syscall 228 id p 0 0 0 0

/-- Wall-clock time in milliseconds since the Unix epoch: for a time another machine compares with its own
clock (gossip's wallclock, a repair request's timestamp) or one printed as a date. The wall clock can be set
back (NTP stepping it, a virtual machine's agent setting it to its host's every few seconds), so how long
something took, a timeout or an interval is measured with `monoMs`, not with these. -/
def nowMs : IO UInt64 := do
  let ts := scratch 16
  let p := Unsafe.addr ts
  readClock 0 (p + 24)
  let sec ← Mem.load64 (p + 24)
  let nsec ← Mem.load64 (p + 32)
  return sec * 1000 + nsec / 1000000

/-- Microseconds on a clock that only moves forward (for measuring how long something took). -/
def nowUs : IO UInt64 := do
  let ts := scratch 16
  let p := Unsafe.addr ts
  readClock 1 (p + 24)
  let sec ← Mem.load64 (p + 24)
  let nsec ← Mem.load64 (p + 32)
  return sec * 1000000 + nsec / 1000

/-- Major page faults of this process so far (`getrusage`'s `ru_majflt`): touches of a mapped file, or of
memory paged out, that had to wait for the disk. 0 if it cannot be told. -/
def majorFaults : IO UInt64 := do
  let ru := scratch 144
  let p := Unsafe.addr ru
  let r ← syscall 98 0 (p + 24) 0 0 0 0
  if isErr r then
    return 0
  -- struct rusage: ru_utime and ru_stime (16 bytes each), then 14 longs, ru_majflt the 6th (at 72)
  Mem.load64 (p + 24 + 72)

/-- The major page faults of process `pid` so far, from `/proc/PID/stat`: its 12th field, the 10th after the
closing parenthesis of the process's name (which may itself hold spaces and parentheses, so the last one
counts). 0 if it cannot be read. -/
def majorFaultsOf (pid : UInt64) : IO UInt64 := do
  let b ← readFile s!"/proc/{pid}/stat" 1024
  let mut last := b.size
  let mut k := 0
  for x in b do
    if x == 41 then
      last := k
    k := k + 1
  if last == b.size then
    return 0
  -- (" S ppid pgrp session tty tpgid flags minflt cminflt majflt ...": each space starts the next field)
  let mut field := 0
  let mut value : UInt64 := 0
  k := 0
  for x in b do
    if k > last then
      if x == 32 then
        if field == 10 then
          return value
        field := field + 1
        value := 0
      else if field == 10 && x >= 48 && x <= 57 then
        value := value * 10 + (x - 48).toUInt64
    k := k + 1
  return 0

/-- Milliseconds on a clock that only moves forward (`CLOCK_MONOTONIC`): for how long something took, a
timeout, an interval, or when something last happened, as this process compares it with its own later
readings. It starts at 2^32 ms (about 49 days), not at the machine's boot, so that `now - window` never
wraps below zero, also on a machine booted minutes ago, and a time of 0 is never a reading. A time that
another machine compares with its own clock, or that is printed as a date, is `nowMs` (or `wallUs`). -/
def monoMs : IO UInt64 := do
  return (← nowUs) / 1000 + 0x100000000

/-- Wall-clock time in microseconds since the Unix epoch (see `nowMs`): when a block is produced. -/
def wallUs : IO UInt64 := do
  let ts := scratch 16
  let p := Unsafe.addr ts
  readClock 0 (p + 24)
  let sec ← Mem.load64 (p + 24)
  let nsec ← Mem.load64 (p + 32)
  return sec * 1000000 + nsec / 1000

-- ---------------------------------------------------------------- processes

/-- `fork()`: returns 0 in the child and the child's pid in the parent. -/
def fork : IO UInt64 := syscall 57 0 0 0 0 0 0

def getpid : IO UInt64 := syscall 39 0 0 0 0 0 0

def kill (pid sig : UInt64) : IO Unit := do
  let _ ← syscall 62 pid sig 0 0 0 0
  pure ()

/-- Reaps one exited child without blocking. Returns its pid, or 0 if none has exited. -/
def reapChild : IO UInt64 := do
  let r ← syscall 61 0xFFFFFFFFFFFFFFFF 0 1 0 0 0
  if isErr r then
    return 0
  return r

/-- Asks the kernel to SIGKILL this process when its parent dies. -/
def dieWithParent : IO Unit := do
  let _ ← syscall 157 1 9 0 0 0 0
  pure ()

def exit (code : UInt64) : IO Unit := do
  let _ ← syscall 231 code 0 0 0 0 0
  pure ()

def argc : IO Nat := do
  let n ← Rt.argc
  return n.toNat

/-- Command-line argument `i` (0 is the program name). -/
def arg (i : Nat) : IO String := do
  let p ← Rt.argv i.toUInt64
  return Unsafe.stringOfAddr p

-- ------------------------------------------------------------ shared memory

/-- Anonymous memory that stays shared across `fork`: the substrate for IPC. Touched as it is mapped
(MAP_POPULATE), so that it is all there from the start and nothing is faulted in later. -/
def mmapShared (len : UInt64) : IO UInt64 := do
  let p ← syscall 9 0 len 3 0x8021 0xFFFFFFFFFFFFFFFF 0
  if isErr p then
    IO.eprintln "mmap(MAP_SHARED) failed"
    exit 1
  return p

/-- Anonymous memory shared across `fork`, its pages made only as they are first touched: for buffers sized
for the largest message that may pass, most of which is never used. -/
def mmapSharedLazy (len : UInt64) : IO UInt64 := do
  let p ← syscall 9 0 len 3 0x21 0xFFFFFFFFFFFFFFFF 0
  if isErr p then
    IO.eprintln "mmap(MAP_SHARED) failed"
    exit 1
  return p

-- ------------------------------------------------------------------ futexes
--
-- The futex syscall is the only kernel service the IPC layer uses. The
-- operations are deliberately the cross-process ones (no FUTEX_PRIVATE_FLAG):
-- the word lives in shared memory and the waiter and waker are different
-- processes.

/-- Sleeps while the 32-bit word at `addr` still equals `expected`, for at
most `timeoutMs` milliseconds. Returns immediately if the word differs. -/
def futexWait (addr expected timeoutMs : UInt64) : IO Unit := do
  let ts := scratch 16
  let p := Unsafe.addr ts
  Mem.store64 (p + 24) (timeoutMs / 1000)
  Mem.store64 (p + 32) ((timeoutMs % 1000) * 1000000)
  let _ ← syscall 202 addr 0 expected (p + 24) 0 0
  pure ()

/-- Wakes up to `n` processes sleeping on the word at `addr`. -/
def futexWake (addr n : UInt64) : IO Unit := do
  let _ ← syscall 202 addr 1 n 0 0 0
  pure ()

-- ------------------------------------------------------------------ sockets

/-- A `struct sockaddr_in` for an IPv4 address (host byte order) and port. -/
def sockaddr (ip : UInt32) (port : UInt16) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 16
  b := b.push 2
  b := b.push 0
  b := b.push (port >>> 8).toUInt8
  b := b.push port.toUInt8
  b := b.push (ip >>> 24).toUInt8
  b := b.push (ip >>> 16).toUInt8
  b := b.push (ip >>> 8).toUInt8
  b := b.push ip.toUInt8
  for _ in [0:8] do
    b := b.push 0
  return b

/-- A 32-bit little-endian integer in memory (socket options, lengths). -/
def int32 (v : UInt32) : ByteArray :=
  (((ByteArray.emptyWithCapacity 8).push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8 |>.push
    (v >>> 24).toUInt8

def udpSocket : IO UInt64 := syscall 41 2 2 0 0 0 0

def tcpSocket : IO UInt64 := syscall 41 2 1 0 0 0 0

def bind (fd : UInt64) (ip : UInt32) (port : UInt16) : IO UInt64 := do
  let sa := sockaddr ip port
  let p := Unsafe.addr sa
  syscall 49 fd (p + 24) 16 0 0 0

def connect (fd : UInt64) (ip : UInt32) (port : UInt16) : IO UInt64 := do
  let sa := sockaddr ip port
  let p := Unsafe.addr sa
  syscall 42 fd (p + 24) 16 0 0 0

/-- Sets a send or receive timeout (`SO_RCVTIMEO` = 20, `SO_SNDTIMEO` = 21). -/
def setTimeout (fd opt ms : UInt64) : IO Unit := do
  let tv := scratch 16
  let p := Unsafe.addr tv
  Mem.store64 (p + 24) (ms / 1000)
  Mem.store64 (p + 32) ((ms % 1000) * 1000)
  let _ ← syscall 54 fd 1 opt (p + 24) 16 0
  pure ()

/-- Sets an integer `SOL_SOCKET` option. -/
def setSockOpt (fd opt : UInt64) (value : UInt32) : IO Unit := do
  let v := int32 value
  let p := Unsafe.addr v
  let _ ← syscall 54 fd 1 opt (p + 24) 4 0
  pure ()

/-- Reads an integer `SOL_SOCKET` option; 0 if it cannot be read. -/
def getSockOpt (fd opt : UInt64) : IO UInt64 := do
  let buf := scratch 16
  let p := Unsafe.addr buf
  Mem.store64 (p + 24) 0
  Mem.store64 (p + 32) 4
  let r ← syscall 55 fd 1 opt (p + 24) (p + 32) 0
  if isErr r then
    return 0
  return (← Mem.load64 (p + 24)) &&& 0xFFFFFFFF

/-- Asks for a larger kernel receive buffer: past `net.core.rmem_max` if the process may
(`SO_RCVBUFFORCE`, with `CAP_NET_ADMIN`), else up to it (`SO_RCVBUF`). `recvBuffer` says what was granted. -/
def setRecvBuffer (fd : UInt64) (bytes : UInt32) : IO Unit := do
  let v := int32 bytes
  let p := Unsafe.addr v
  let r ← syscall 54 fd 1 33 (p + 24) 4 0
  if isErr r then
    setSockOpt fd 8 bytes

/-- The receive buffer the kernel gave a socket, in the terms `setRecvBuffer` asks in (`SO_RCVBUF` reads
back twice that). -/
def recvBuffer (fd : UInt64) : IO UInt64 := do
  return (← getSockOpt fd 8) / 2

/-- A listening TCP socket on `ip:port` (`SO_REUSEADDR` set). Returns the
descriptor, or an error value (`isErr`). -/
def listenTcp (ip : UInt32) (port : UInt16) : IO UInt64 := do
  let fd ← tcpSocket
  if isErr fd then
    return fd
  setSockOpt fd 2 1
  let r ← bind fd ip port
  if isErr r then
    close fd
    return r
  let r ← syscall 50 fd 64 0 0 0 0
  if isErr r then
    close fd
    return r
  return fd

/-- Waits for the next connection on a listening socket. -/
def accept (fd : UInt64) : IO UInt64 := syscall 43 fd 0 0 0 0 0

/-- Sends all of `data` on a connected socket. Uses `MSG_NOSIGNAL`, so a
peer that hangs up early yields an error instead of a fatal SIGPIPE. -/
def sendAll (fd : UInt64) (data : ByteArray) : IO Bool := do
  let p := Unsafe.addr data
  let total := data.size.toUInt64
  let mut off : UInt64 := 0
  while off < total do
    let r ← syscall 44 fd (p + 24 + off) (total - off) 0x4000 0 0
    if isErr r || r == 0 then
      return false
    off := off + r
  return true

/-- `sendAll`, given up once `nowUs` passes `deadline`: a peer that takes the bytes slowly, a few at a
time, cannot keep it sending (each call waits at most the socket's send timeout). -/
def sendAllBy (fd : UInt64) (data : ByteArray) (deadline : UInt64) : IO Bool := do
  let p := Unsafe.addr data
  let total := data.size.toUInt64
  let mut off : UInt64 := 0
  while off < total do
    if (← nowUs) >= deadline then
      return false
    let r ← syscall 44 fd (p + 24 + off) (total - off) 0x4000 0 0
    if isErr r || r == 0 then
      return false
    off := off + r
  return true

/-- The local port a socket is bound to. -/
def localPort (fd : UInt64) : IO UInt16 := do
  let sa := sockaddr 0 0
  let p := Unsafe.addr sa
  let len := int32 16
  let lp := Unsafe.addr len
  let _ ← syscall 51 fd (p + 24) (lp + 24) 0 0 0
  let hi ← Mem.load8 (p + 26)
  let lo ← Mem.load8 (p + 27)
  return ((hi <<< 8) ||| lo).toUInt16

def sendTo (fd : UInt64) (ip : UInt32) (port : UInt16) (data : ByteArray) : IO UInt64 := do
  let sa := sockaddr ip port
  let sp := Unsafe.addr sa
  let p := Unsafe.addr data
  syscall 44 fd (p + 24) data.size.toUInt64 0 (sp + 24) 16

/-- A received UDP datagram and where it came from. -/
structure Datagram where
  data : ByteArray
  ip : UInt32
  port : UInt16

/-- Receives one datagram of at most `max` bytes, with `recvfrom` flags (`MSG_DONTWAIT` = 0x40 not to
wait). On timeout or error the returned datagram is empty. -/
def recvFromWith (fd : UInt64) (max : Nat) (flags : UInt64) : IO Datagram := do
  let buf := scratch max
  let p := Unsafe.addr buf
  let sa := sockaddr 0 0
  let sp := Unsafe.addr sa
  let len := int32 16
  let lp := Unsafe.addr len
  let r ← syscall 45 fd (p + 24) max.toUInt64 flags (sp + 24) (lp + 24)
  if isErr r then
    return ⟨ByteArray.empty, 0, 0⟩
  let buf ← setSize buf r
  let p0 ← Mem.load8 (sp + 26)
  let p1 ← Mem.load8 (sp + 27)
  let a0 ← Mem.load8 (sp + 28)
  let a1 ← Mem.load8 (sp + 29)
  let a2 ← Mem.load8 (sp + 30)
  let a3 ← Mem.load8 (sp + 31)
  let ip := (a0 <<< 24) ||| (a1 <<< 16) ||| (a2 <<< 8) ||| a3
  return ⟨buf, ip.toUInt32, ((p0 <<< 8) ||| p1).toUInt16⟩

/-- Receives one datagram of at most `max` bytes. On timeout or error the
returned datagram is empty. -/
def recvFrom (fd : UInt64) (max : Nat) : IO Datagram := recvFromWith fd max 0

/-- One classic-BPF instruction (`struct sock_filter`) at index `i` of the program at `f`. -/
def filterAt (f i code jt jf k : UInt64) : IO Unit := do
  Mem.store16 (f + i * 8) code
  Mem.store8 (f + i * 8 + 2) jt
  Mem.store8 (f + i * 8 + 3) jf
  Mem.store32 (f + i * 8 + 4) k

/-- From now on the kernel refuses this process (and anything it forks) any new memory: `mmap`, `mremap`
and `brk` fail with ENOMEM, by a seccomp filter that cannot be lifted. For a tile whose memory was all
taken up front (`Rt.arena`) and whose setting up is done. False if the kernel would not install it.

The filter, in classic BPF: on another architecture, kill; a syscall numbered for the x32 ABI, or one
of the three, ENOMEM; anything else, allowed. -/
def forbidNewMemory : IO Bool := do
  let prog := scratch 80
  let f := Unsafe.addr prog + 24
  filterAt f 0 0x20 0 0 4                 -- A := arch
  filterAt f 1 0x15 1 0 0xC000003E        -- x86-64: on
  filterAt f 2 0x06 0 0 0x80000000        -- else kill the process
  filterAt f 3 0x20 0 0 0                 -- A := syscall number
  filterAt f 4 0x35 4 0 0x40000000        -- x32 numbering: refuse
  filterAt f 5 0x15 3 0 9                 -- mmap: refuse
  filterAt f 6 0x15 2 0 25                -- mremap: refuse
  filterAt f 7 0x15 1 0 12                -- brk: refuse
  filterAt f 8 0x06 0 0 0x7FFF0000        -- allow
  filterAt f 9 0x06 0 0 0x0005000C        -- ENOMEM
  let fp := scratch 16
  let fa := Unsafe.addr fp + 24
  Mem.store64 fa 10
  Mem.store64 (fa + 8) f
  let _ ← syscall 157 38 1 0 0 0 0
  let r ← syscall 157 22 2 fa 0 0 0
  return prog.size + fp.size == 0 && r == 0

/-- Gives up every capability, ambient ones included: for a process whose privileged setting up is done. -/
def dropCapabilities : IO Bool := do
  let _ ← syscall 157 47 4 0 0 0 0
  let b := scratch 32
  let p := Unsafe.addr b + 24
  Mem.fill p 0 32
  Mem.store32 p 0x20080522
  let r ← syscall 126 p (p + 8) 0 0 0 0
  return b.size == 0 && !(isErr r)

-- ---------------------------------------------------- large files and pipes

/-- Opens a file. `flags`: 0 read, 0x42 read and write, creating it, 0x241 write, creating and emptying it, 0x242 the same and readable,
0x441 write at the end, creating it. Returns the descriptor, or an error (`isErr`). -/
def openFile (path : String) (flags : UInt64) : IO UInt64 := do
  let cpath := path.toUTF8.push 0
  let p := Unsafe.addr cpath
  syscall 2 (p + 24) flags 0x1a4 0 0 0

/-- Writes `len` bytes starting at address `addr`, all of them. -/
def writeFrom (fd addr len : UInt64) : IO Bool := do
  let mut off : UInt64 := 0
  while off < len do
    let r ← syscall 1 fd (addr + off) (len - off) 0 0 0
    if isErr r || r == 0 then
      -- (an interrupted call is simply made again)
      if errno r != 4 then
        return false
    else
      off := off + r
  return true

/-- Writes all of `data`. -/
def writeFully (fd : UInt64) (data : ByteArray) : IO Bool :=
  writeFrom fd (Unsafe.addr data + 24) data.size.toUInt64

/-- Reads exactly `len` bytes at offset `off` of a file. Returns fewer only at the end of the file or when the
kernel refuses a read (`readFault` tells which); an interrupted read is made again. -/
def readAt (fd off : UInt64) (len : Nat) : IO ByteArray := do
  let buf := scratch len
  let p := Unsafe.addr buf
  let mut got : UInt64 := 0
  while got < len.toUInt64 do
    let r ← syscall 17 fd (p + 24 + got) (len.toUInt64 - got) (off + got) 0 0
    if isErr r || r == 0 then
      if r == 0 || errno r != 4 then
        break
    else
      got := got + r
  setSize buf got

/-- Why `readAt` stopped at offset `off`, for a message: what a read of the byte there gives now. 0 if the file
ends there; 1 if it can be read (what failed has passed); else the error (`isErr`, `errno`). -/
def readFault (fd off : UInt64) : IO UInt64 := do
  let buf := scratch 1
  let mut r ← syscall 17 fd (Unsafe.addr buf + 24) 1 off 0 0
  while isErr r && errno r == 4 do
    r ← syscall 17 fd (Unsafe.addr buf + 24) 1 off 0 0
  return r

/-- The path an open file has (as `/proc/self/fd` says), for a message; "file descriptor N" if it cannot be had. -/
def fdPath (fd : UInt64) : IO String := do
  let link := s!"/proc/self/fd/{fd}".toUTF8.push 0
  let buf := scratch 4096
  let r ← syscall 89 (Unsafe.addr link + 24) (Unsafe.addr buf + 24) 4096 0 0 0
  if isErr r || r == 0 then
    return s!"file descriptor {fd}"
  return String.fromUTF8! (← setSize buf r)

/-- The size of an open file. -/
def fileSize (fd : UInt64) : IO UInt64 := do
  let st := scratch 144
  let p := Unsafe.addr st
  let r ← syscall 5 fd (p + 24) 0 0 0 0
  if isErr r then
    return 0
  Mem.load64 (p + 24 + 48)

/-- The size of an open file, or why it cannot be had: `(0, size)`, or `(errno, 0)`. -/
def sizeOfFd (fd : UInt64) : IO (UInt64 × UInt64) := do
  let st := scratch 144
  let p := Unsafe.addr st
  let r ← syscall 5 fd (p + 24) 0 0 0 0
  if isErr r then
    return (errno r, 0)
  return (0, ← Mem.load64 (p + 24 + 48))

/-- The size of the file at `path`, telling apart why it cannot be found: `(0, size)`, `(2, 0)` when there is
no such file (ENOENT), and `(errno, 0)` when there is one that cannot be opened or looked at. -/
def sizeOrWhy (path : String) : IO (UInt64 × UInt64) := do
  let fd ← openFile path 0
  if isErr fd then
    return (errno fd, 0)
  let r ← sizeOfFd fd
  close fd
  return r

/-- True if `path` names a regular file of the given length, without opening it for writing. -/
def regularFileOfSize (path : String) (length : UInt64) : IO Bool := do
  let name := path.toUTF8.push 0
  let st := scratch 144
  let p := Unsafe.addr st + 24
  let r ← syscall 4 (Unsafe.addr name + 24) p 0 0 0 0  -- stat
  if isErr r then
    return false
  let mode ← Mem.load32 (p + 24)
  let size ← Mem.load64 (p + 48)
  return (mode &&& 0xf000) == 0x8000 && size == length

/-- A pipe: what is written to the second descriptor is read from the first. -/
def pipe : IO (UInt64 × UInt64) := do
  let fds := scratch 8
  let p := Unsafe.addr fds
  let r ← syscall 22 (p + 24) 0 0 0 0 0
  if isErr r then
    IO.eprintln "pipe failed"
    exit 1
  let reading ← Mem.load32 (p + 24)
  let writing ← Mem.load32 (p + 28)
  return (reading, writing)

/-- Reads from `fd` no longer wait: one with nothing to read fails at once (`read` then gives an empty
array), as one at end of file does. -/
def setNonBlocking (fd : UInt64) : IO Unit := do
  -- fcntl(fd, F_SETFL, O_NONBLOCK)
  let _ ← syscall 72 fd 4 0x800 0 0 0
  pure ()

/-- Asks for a pipe that holds `bytes` before a writer has to wait. -/
def setPipeSize (fd bytes : UInt64) : IO Unit := do
  let _ ← syscall 72 fd 1031 bytes 0 0 0
  pure ()

/-- Writing to a pipe nobody reads then fails with an error instead of ending the process. -/
def ignoreBrokenPipes : IO Unit := do
  let act := scratch 32
  let p := Unsafe.addr act
  Mem.fill (p + 24) 0 32
  Mem.store64 (p + 24) 1
  let _ ← syscall 13 13 (p + 24) 0 8 0 0
  pure ()

/-- SIGINT and SIGTERM, as a signal set (bit `n - 1` for signal `n`). -/
def stopSignals : UInt64 := 0x4002

/-- Holds SIGINT and SIGTERM back: from now on neither ends the process, and each waits, pending, until
`stopAsked` takes it. Processes forked after this hold them back too (a stop sent to the whole process
group is then the parent's to act on: the children end with it, through `dieWithParent`). -/
def holdStopSignals : IO Unit := do
  let set := scratch 8
  let p := Unsafe.addr set
  Mem.store64 (p + 24) stopSignals
  -- rt_sigprocmask(SIG_BLOCK, set, NULL, 8)
  let _ ← syscall 14 0 (p + 24) 0 8 0 0
  pure ()

/-- Takes a SIGINT or SIGTERM held back by `holdStopSignals`, without waiting: the signal's number, or
0 if none is pending. -/
def stopAsked : IO UInt64 := do
  let buf := scratch 24
  let p := Unsafe.addr buf
  Mem.store64 (p + 24) stopSignals
  -- (a timeout of zero: rt_sigtimedwait only looks)
  Mem.store64 (p + 32) 0
  Mem.store64 (p + 40) 0
  let r ← syscall 128 (p + 24) 0 (p + 32) 8 0 0
  if isErr r then
    return 0
  return r

/-- Creates a directory with mode 0755 and returns the kernel result (zero or a negative errno). -/
def mkdirResult (path : String) : IO UInt64 := do
  let cpath := path.toUTF8.push 0
  syscall 83 (Unsafe.addr cpath + 24) 0x1ed 0 0 0 0

/-- Attempts to create a directory, ignoring the result. -/
def mkdir (path : String) : IO Unit := do
  let _ ← mkdirResult path
  pure ()

def unlink (path : String) : IO Unit := do
  let cpath := path.toUTF8.push 0
  let p := Unsafe.addr cpath
  let _ ← syscall 87 (p + 24) 0 0 0 0 0
  pure ()

/-- Waits until what was written to a file is on the disk. False if the kernel says it may not be (an error
of the disk's): what was written then cannot be counted on, even if it reads back now. -/
def sync (fd : UInt64) : IO Bool := do
  return !(isErr (← syscall 74 fd 0 0 0 0 0))

/-- Cuts a file to `length` bytes; false if the kernel refuses. -/
def cutTo (fd length : UInt64) : IO Bool := do
  return !(isErr (← syscall 77 fd length 0 0 0 0))

/-- Cuts a file to `length` bytes. -/
def truncate (fd length : UInt64) : IO Unit := do
  let _ ← cutTo fd length
  pure ()

/-- The unit statfs counts blocks in: the fragment size `f_frsize`, or `f_bsize` where the filesystem
reports no fragment size (glibc's statvfs does the same). `f_bsize` is only the preferred size for
reads and writes: on virtiofs it is 256 times the fragment size. -/
def blockUnit (bsize frsize : UInt64) : UInt64 := if frsize == 0 then bsize else frsize

/-- Bytes free for an ordinary user and bytes in all, on the filesystem holding `path`; (0, 0) if that
cannot be told. -/
def diskSpace (path : String) : IO (UInt64 × UInt64) := do
  let cpath := path.toUTF8.push 0
  let p := Unsafe.addr cpath
  let st := scratch 120
  let q := Unsafe.addr st
  let r ← syscall 137 (p + 24) (q + 24) 0 0 0 0
  if isErr r then
    return (0, 0)
  -- struct statfs: f_bsize at 8, f_blocks at 16, f_bavail at 32, f_frsize at 72
  let unit := blockUnit (← Mem.load64 (q + 24 + 8)) (← Mem.load64 (q + 24 + 72))
  let blocks ← Mem.load64 (q + 24 + 16)
  let available ← Mem.load64 (q + 24 + 32)
  return (unit * available, unit * blocks)

/-- Bytes free for an ordinary user on the filesystem holding `path`; 0 if that cannot be told. -/
def freeSpace (path : String) : IO UInt64 := do
  return (← diskSpace path).1

/-- Private zeroed memory, straight from the kernel: for tables too large for the heap. Returns 0 on failure. -/
def mapMemory (len : UInt64) : IO UInt64 := do
  let p ← syscall 9 0 len 3 0x22 0xFFFFFFFFFFFFFFFF 0
  return if isErr p then 0 else p

/-- Maps a file for reading and writing, shared with every process that maps it. Returns 0 on failure. -/
def mapShared (fd len : UInt64) : IO UInt64 := do
  let p ← syscall 9 0 len 3 1 fd 0
  return if isErr p then 0 else p

/-- Maps a whole file for reading. Returns 0 on failure. -/
def mapFile (fd len : UInt64) : IO UInt64 := do
  let p ← syscall 9 0 len 1 2 fd 0
  return if isErr p then 0 else p

/-- Maps a whole file as a private copy, readable and writable: what is written changes the memory, never the
file. Returns 0 on failure. -/
def mapPrivate (fd len : UInt64) : IO UInt64 := do
  let p ← syscall 9 0 len 3 2 fd 0
  return if isErr p then 0 else p

/-- Renames `src` to `dst`, replacing what is at `dst`. -/
def rename (src dst : String) : IO Bool := do
  let s := src.toUTF8.push 0
  let d := dst.toUTF8.push 0
  let r ← syscall 82 (Unsafe.addr s + 24) (Unsafe.addr d + 24) 0 0 0 0
  return !(isErr r)

def unmap (addr len : UInt64) : IO Unit := do
  let _ ← syscall 11 addr len 0 0 0 0
  pure ()

-- ------------------------------------------------------------ directories watched

/-- A descriptor that tells of files arriving in the directories it watches (`inotify_init1`; its reads do not
block, and it is closed on exec), or an error (`isErr`). -/
def watchInit : IO UInt64 := syscall 294 0x80800 0 0 0 0 0

/-- Watches `dir` on `fd` (`watchInit`) for files renamed into it or closed after being written (IN_MOVED_TO,
IN_CLOSE_WRITE). False if it cannot be watched. -/
def watchDir (fd : UInt64) (dir : String) : IO Bool := do
  let name := dir.toUTF8.push 0
  let r ← syscall 254 fd (Unsafe.addr name + 24) 0x88 0 0 0
  return !(isErr r)

/-- The 4-byte little-endian number at `o` in `b` (0 for bytes past its end). -/
def le32 (b : ByteArray) (o : UInt64) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  for k in [0:4] do
    let i := o.toNat + k
    if h : i < b.size then
      v := v ||| (b[i].toUInt64 <<< (8 * k).toUInt64)
  return v

/-- The names of the files `fd` (`watchInit`) has told of since it was last asked, in the order they came; and
whether the kernel dropped some (IN_Q_OVERFLOW: its queue was full). -/
def watched (fd : UInt64) : IO (Array ByteArray × Bool) := do
  let mut names : Array ByteArray := Array.emptyWithCapacity 8
  let mut lost := false
  repeat
    let b ← read fd 4096
    if b.size < 16 then
      break
    -- (each event: its watch, mask, cookie and the length of its name, 4 bytes each; then the name, padded with zeros)
    let size := b.size.toUInt64
    let mut o : UInt64 := 0
    while o + 16 <= size do
      let mask := le32 b (o + 4)
      let len := le32 b (o + 12)
      if mask &&& 0x4000 != 0 then
        lost := true
      let mut name := ByteArray.emptyWithCapacity 32
      let mut k : UInt64 := o + 16
      while k < o + 16 + len do
        let c := if h : k.toNat < b.size then b[k.toNat] else 0
        if c == 0 then
          break
        name := name.push c
        k := k + 1
      if name.size != 0 then
        names := names.push name
      o := o + 16 + len
  return (names, lost)

/-- Waits up to `ms` milliseconds for `fd` to have something to read (`poll`). True if it has. -/
def waitReadable (fd ms : UInt64) : IO Bool := do
  let pfd := scratch 8
  let p := Unsafe.addr pfd + 24
  Mem.store32 p fd
  -- (POLLIN; what came back, zeroed)
  Mem.store16 (p + 4) 1
  Mem.store16 (p + 6) 0
  let r ← syscall 7 p 1 ms 0 0 0
  return !(isErr r) && r != 0

/-- When the file at `path` was last written (its mtime), in milliseconds since the Unix epoch as `nowMs` counts
them; 0 if it cannot be looked at. -/
def writtenMs (path : String) : IO UInt64 := do
  let name := path.toUTF8.push 0
  let st := scratch 144
  let p := Unsafe.addr st + 24
  let r ← syscall 4 (Unsafe.addr name + 24) p 0 0 0 0  -- stat
  if isErr r then
    return 0
  let sec ← Mem.load64 (p + 88)
  let nsec ← Mem.load64 (p + 96)
  return sec * 1000 + nsec / 1000000

/-- Waits for a child to exit. Returns its pid and how it ended (0 = normally, with success), or pid 0 if there are no children. -/
def waitChild : IO (UInt64 × UInt64) := do
  let st := scratch 8
  let p := Unsafe.addr st
  Mem.store64 (p + 24) 0
  let r ← syscall 61 0xFFFFFFFFFFFFFFFF (p + 24) 0 0 0 0
  if isErr r then
    return (0, 0)
  let status ← Mem.load32 (p + 24)
  return (r, status)

end Sys
