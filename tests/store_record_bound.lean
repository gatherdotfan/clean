import Solana.Accounts
import Crypto.Sha256
import RunReplay

/-! A record whose header says more than any record holds is not read: no allocation of what it says, the read
fails as one that cannot be read does (`Accounts.Shard.holds`, `recordAt`, `find`, `fault`, `reopen`).

A log holds five accounts. Its file is then damaged in three of their headers: one says its data is stored in
4 GB, one that it has just over the most data an account can have (10 MiB), and one says 5 MiB, a length the store
writes but more than is left of the log. Read with the process's memory bounded to 256 MB more than it has (so that
an allocation of what a header says would fail), each damaged one cannot be read, by `recordAt` or `find`, and
`fault` says why; the others read whole. `RunReplay.World.fromStoreOr` gives none for them, and `fromStore`, which
stops the run, stops it (exit 1). Opened again to go on filling (`reopen`), the damaged log is refused.
(Runs as machine code only: it uses files and system calls.) -/

open RunReplay

def base : String := "build/tests/store-record-bound"

def owner : ByteArray := Sha256.hash "owner".toUTF8

def address (i : Nat) : ByteArray := Sha256.hash (s!"account {i}").toUTF8

def dataOf (i n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for k in [0:n] do
    b := b.push ((i * 37 + k * 11) % 251 + 1).toUInt8
  return b

def recordOf (i : Nat) : ByteArray :=
  let data := dataOf i (100 + 50 * i)
  Accounts.recordFrom (address i ++ owner) 0 32 (1000 + i.toUInt64) Accounts.noRent 5 false data 0 data.size

/-- `b` with the four bytes at `o` the little-endian `v`. -/
def putU32At (b : ByteArray) (o : Nat) (v : UInt32) : ByteArray :=
  b.extract 0 o ++ (Wire.putU64 (ByteArray.emptyWithCapacity 8) v.toUInt64).extract 0 4 ++ b.extract (o + 4) b.size

/-- A number in /proc/self/status (`name` with its colon), in kB; 0 if not there. -/
def statusKb (field : String) : IO UInt64 := do
  let b ← Sys.readFile "/proc/self/status" 65536
  let name := field.toUTF8
  let mut i := 0
  while i + name.size <= b.size do
    if b.extract i (i + name.size) == name then
      let mut j := i + name.size
      let mut kb : UInt64 := 0
      while j < b.size && (Wire.u8 b j == 32 || Wire.u8 b j == 9 || (Wire.u8 b j >= 48 && Wire.u8 b j <= 57)) do
        if Wire.u8 b j >= 48 && kb < 0x10000000000 then
          kb := kb * 10 + (Wire.u8 b j - 48)
        j := j + 1
      return kb
    i := i + 1
  return 0

/-- Bounds this process's address space (RLIMIT_AS) to `bytes`. -/
def boundMemory (bytes : UInt64) : IO Unit := do
  let rl := Sys.scratch 16
  Mem.store64 (Unsafe.addr rl + 24) bytes
  Mem.store64 (Unsafe.addr rl + 32) bytes
  let _ ← Sys.syscall 160 9 (Unsafe.addr rl + 24) 0 0 0 0
  pure ()

def has (s pattern : String) : Bool :=
  RunBlock.findAt s.toUTF8 pattern.toUTF8 0 < s.toUTF8.size

def main : IO Unit := do
  Sys.mkdir "build"
  Sys.mkdir "build/tests"
  Sys.mkdir base
  let dir := s!"{base}/log"
  Sys.mkdir dir
  let mut shard ← Accounts.Shard.create dir 0 7
  let mut pending := ByteArray.empty
  let mut offsets : Array Nat := Array.emptyWithCapacity 5
  for i in [0:5] do
    let r := recordOf i
    offsets := offsets.push pending.size
    let (entry, loc) ← shard.locate pending r 0
    shard ← shard.point entry (loc == Accounts.none_) (Accounts.Shard.keyOf r 0) (shard.flushed + pending.size.toUInt64)
    pending := pending ++ r
  let _ ← shard.close pending dir 0
  -- the damage: 1 stored in 4 GB; 2 just over the most data; 3 a length the store writes, past the log's end
  let path := Accounts.Shard.path dir "accounts" 0
  let mut log ← Sys.readFile path 0x1000000
  let over := (Accounts.maxData + 1).toUInt32
  let five : UInt32 := 5 * 1048576
  log := putU32At log (offsets[1]! + 84) 0xFFFFFFFF
  log := putU32At log (offsets[2]! + 80) over
  log := putU32At log (offsets[2]! + 84) over
  log := putU32At log (offsets[3]! + 80) five
  log := putU32At log (offsets[3]! + 84) five
  let _ ← Sys.writeFileMode path log 0x1a4
  let size := log.size
  let pid ← Sys.fork
  if pid == 0 then
    let vm ← statusKb "VmSize:"
    boundMemory (1024 * vm + 268435456)
    let s ← Accounts.Shard.openRead dir 0 7
    let peak ← statusKb "VmHWM:"
    let w : World := ⟨#[s], Array.emptyWithCapacity 0, Held.empty 1024, Array.emptyWithCapacity 0, Held.empty 1024,
      ByteArray.empty, AccountCache.off, Held.empty 1⟩
    for i in [0:5] do
      let key := address i
      let (_, loc) ← s.locate ByteArray.empty key 0
      let r ← s.recordAt ByteArray.empty loc
      let (entry, _, f) ← s.find ByteArray.empty key
      let why ← s.fault ByteArray.empty loc
      let soft ← w.fromStoreOr key false
      let said :=
        if has why "no record the store writes says that" then "its header's lengths are none the store writes"
        else if has why "runs past the log's end" then "it would run past the log's end"
        else "no reason"
      if r.size == (recordOf i).size && f == r && entry != 0 && soft.isSome then
        IO.println s!"account {i}: read whole ({r.size} bytes), by recordAt, find and fromStoreOr"
      else if r.size == 0 && f.size == 0 && entry != 0 && soft.isNone then
        IO.println s!"account {i}: cannot be read, by recordAt, find or fromStoreOr; fault says {said}"
      else
        IO.println s!"account {i}: WRONG ({r.size} and {f.size} bytes, entry {entry}, {soft.isSome})"
    let peakAfter ← statusKb "VmHWM:"
    IO.println s!"memory: {if peakAfter < peak + 65536 then "the most it held grew by less than 64 MB" else s!"GREW BY {(peakAfter - peak) / 1024} MB"}"
    -- stopping: a read that must have the account stops the run
    let strict ← Sys.fork
    if strict == 0 then
      let _ ← w.fromStore (address 1)
      Sys.exit 0
    let (_, st) ← Sys.waitChild
    IO.println s!"a read that must have account 1: {if st >>> 8 == 1 then "the run stops (exit 1)" else s!"NOT STOPPED ({st})"}"
    Sys.exit 0
  let (_, status) ← Sys.waitChild
  if status != 0 then
    IO.println s!"the reads did not end well: status {status}"
  -- opened again to go on filling: refused
  let again ← Accounts.Shard.reopen dir 0 7 size.toUInt64 false
  IO.println s!"the damaged log opened again: {if again.failed then "refused" else "TAKEN"}"
