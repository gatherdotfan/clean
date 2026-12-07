import Solana.Accounts
import RunReplay

/-! A read of the accounts store that fails is not an account that is not there (`RunReplay.World.stored`).

Replay looks an account up in the logs of changes, newest first, and then in the snapshot's store. Only an
address that no log and no shard holds may be taken for an account that does not exist; and an address the
newest log holds must come from that log, never from an older one or from the snapshot. A log that cannot be
read where its index points (cut short, or a read the kernel refuses) is neither: the lookup must fail, so
that the block in progress stops, instead of going on with an account that is empty or stale. (Each lookup
runs in a child process: one that a read error stops is said to have refused.)

Here the snapshot's store holds account A at 100 lamports, and a log of changes holds A at 200; account B is in
neither. The log is then made unreadable in three ways: cut to nothing, put where a directory is (so that
every read of it fails with EISDIR), and, last, every pread64 of the process made to fail with EIO by a
seccomp filter. The snapshot's own log is cut short too, once whole and once in the middle of A's record.
(Runs as machine code only: it uses files and system calls.) -/

open RunReplay

def base : String := "build/tests/store-read-error"

def bytes (n : Nat) (fill : UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for _ in [0:n] do
    b := b.push fill
  return b

def owner : ByteArray := bytes 32 7

def key (c : UInt8) : ByteArray := bytes 32 c

def recordOf (k : ByteArray) (lamports : UInt64) : ByteArray :=
  let data := bytes 300 (lamports % 251 + 1).toUInt8
  Accounts.record (k ++ owner ++ data) 0 32 lamports Accounts.noRent 5 false 64 data.size

/-- A shard (id 0) in `dir` holding `records`, closed. -/
def fill (dir : String) (records : Array ByteArray) : IO Unit := do
  Sys.mkdir dir
  let mut shard ← Accounts.Shard.create dir 0 7
  let mut pending := ByteArray.empty
  for r in records do
    let (entry, loc) ← shard.locate pending r 0
    shard ← shard.point entry (loc == Accounts.none_) (Accounts.Shard.keyOf r 0) (shard.flushed + pending.size.toUInt64)
    pending := pending ++ r
  let _ ← shard.close pending dir 0

def cutTo (path : String) (length : UInt64) : IO Unit := do
  let fd ← Sys.openFile path 2
  Sys.truncate fd length
  Sys.close fd

/-- The world replay starts from: the snapshot's store in `snap`, and the logs of changes in `logs`, newest first. -/
def world (snap : String) (logs : Array String) : IO World := do
  let shard ← Accounts.Shard.openRead snap 0 7
  let mut overlays : Array Accounts.Shard := #[]
  for d in logs do
    overlays := overlays.push (← Accounts.Shard.openRead d 0 7)
  return ⟨#[shard], overlays, Held.empty 1024, #[], Held.empty 1024, ByteArray.empty, AccountCache.off, Held.empty 1⟩

/-- Looks `k` up in a child process, which says what it found and ends; one that ends otherwise than with
success (a read error stopping it) is said to have refused. -/
def say (what : String) (w : World) (k : ByteArray) : IO Unit := do
  let pid ← Sys.fork
  if pid == 0 then
    let a ← w.stored k
    IO.println s!"{what}: {a.lamports} lamports, {a.data.size} bytes of data"
    Sys.exit 0
  let (_, status) ← Sys.waitChild
  if status != 0 then
    IO.println s!"{what}: refused (the store could not be read)"

/-- From now on every pread64 of this process fails with EIO (as `Sys.forbidNewMemory` installs its filter). -/
def preadFails : IO Bool := do
  let prog := Sys.scratch 56
  let f := Unsafe.addr prog + 24
  Sys.filterAt f 0 0x20 0 0 4                 -- A := arch
  Sys.filterAt f 1 0x15 1 0 0xC000003E        -- x86-64: on
  Sys.filterAt f 2 0x06 0 0 0x80000000        -- else kill the process
  Sys.filterAt f 3 0x20 0 0 0                 -- A := syscall number
  Sys.filterAt f 4 0x15 0 1 17                -- pread64:
  Sys.filterAt f 5 0x06 0 0 0x00050005        --   EIO
  Sys.filterAt f 6 0x06 0 0 0x7FFF0000        -- anything else: allowed
  let fp := Sys.scratch 16
  let fa := Unsafe.addr fp + 24
  Mem.store64 fa 7
  Mem.store64 (fa + 8) f
  let _ ← Sys.syscall 157 38 1 0 0 0 0
  let r ← Sys.syscall 157 22 2 fa 0 0 0
  return prog.size + fp.size == 0 && r == 0

def main : IO Unit := do
  Sys.mkdir "build"
  Sys.mkdir "build/tests"
  Sys.mkdir base
  let a := key 0xA1
  let b := key 0xB2
  let snapRecords := #[recordOf a 100, recordOf (key 0xC3) 300]
  let logRecords := #[recordOf a 200]
  -- whole: A as the log has it, B not there
  fill s!"{base}/snap" snapRecords
  fill s!"{base}/log" logRecords
  let w ← world s!"{base}/snap" #[s!"{base}/log"]
  say "whole: A" w a
  say "whole: B, in no log and not in the snapshot" w b
  -- the log of changes cut to nothing: its index still points into it
  fill s!"{base}/log-cut" logRecords
  cutTo (Accounts.Shard.path s!"{base}/log-cut" "accounts" 0) 0
  say "log of changes cut to nothing: A" (← world s!"{base}/snap" #[s!"{base}/log-cut"]) a
  -- the log of changes cut in the middle of A's record (its header whole, its data not)
  fill s!"{base}/log-half" logRecords
  cutTo (Accounts.Shard.path s!"{base}/log-half" "accounts" 0) (Accounts.headerSize + 100).toUInt64
  say "log of changes cut inside A's data: A" (← world s!"{base}/snap" #[s!"{base}/log-half"]) a
  -- the log of changes a directory: open succeeds, every read fails (EISDIR)
  fill s!"{base}/log-dir" logRecords
  Sys.unlink (Accounts.Shard.path s!"{base}/log-dir" "accounts" 0)
  Sys.mkdir (Accounts.Shard.path s!"{base}/log-dir" "accounts" 0)
  say "log of changes unreadable (EISDIR): A" (← world s!"{base}/snap" #[s!"{base}/log-dir"]) a
  -- the snapshot's store cut short, no log of changes
  fill s!"{base}/snap-cut" snapRecords
  cutTo (Accounts.Shard.path s!"{base}/snap-cut" "accounts" 0) 0
  say "snapshot's store cut to nothing: A" (← world s!"{base}/snap-cut" #[]) a
  fill s!"{base}/snap-half" snapRecords
  cutTo (Accounts.Shard.path s!"{base}/snap-half" "accounts" 0) (Accounts.headerSize + 100).toUInt64
  say "snapshot's store cut inside A's data: A" (← world s!"{base}/snap-half" #[]) a
  -- last: every read the kernel refuses (EIO), the store whole
  let w2 ← world s!"{base}/snap" #[s!"{base}/log"]
  IO.println s!"pread64 made to fail with EIO: {← preadFails}"
  say "every read EIO: A" w2 a
