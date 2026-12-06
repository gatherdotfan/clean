import Solana.Accounts
import RunReplay

/-! Saving over a log that cannot be read stops the save; it never writes the index at an entry of 0
(`RunReplay.World.save`).

`save` writes each changed account to the newest log of changes, and points that log's index at it. Where the
index already has the address, the log is read there to be sure it is the same one (`Accounts.Shard.locate`);
a log that cannot be read gives no place in the index (an entry of 0). The save must then stop, saying why,
and never write to the index there (address 8 of memory, which kills the process).

Here an account A, changed by a final block, is saved twice, each time in a child process: once over a log
that reads, and once over one whose index holds A but whose log is a directory, so that every read of it fails
(EISDIR). (Runs as machine code only: it uses files and system calls.) -/

open RunReplay

def base : String := "build/tests/save-unreadable-log"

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

/-- The world as a final block that changed A leaves it: the snapshot's store in `snap`, and `log` the log of
changes `save` writes to. -/
def world (snap : String) (log : Accounts.Shard) (a : ByteArray) : IO World := do
  let shard ← Accounts.Shard.openRead snap 0 7
  let w : World := ⟨#[shard], #[log], Held.empty 1024, #[], Held.empty 1024, ByteArray.empty, AccountCache.off, Held.empty 1⟩
  let w1 := w.keep ⟨a, owner, 300, bytes 10 1, false⟩ true
  return w1.settle w1.top

/-- Saves `w` in a child process, and says how that ended. -/
def save (what : String) (w : World) : IO Unit := do
  let pid ← Sys.fork
  if pid == 0 then
    let saved ← w.save 9
    IO.println s!"{what}: saved, the log {saved.logged} bytes long{if saved.overlays[0]!.failed then ", failed" else ""}"
    Sys.exit 0
  let (_, status) ← Sys.waitChild
  if status &&& 0x7F != 0 then
    IO.println s!"{what}: killed by signal {status &&& 0x7F}"
  else if status != 0 then
    IO.println s!"{what}: the save stopped (exit {status >>> 8})"

def main : IO Unit := do
  Sys.mkdir "build"
  Sys.mkdir "build/tests"
  Sys.mkdir base
  let a := key 0xA1
  fill s!"{base}/snap" #[recordOf a 100]
  -- a log that reads, holding A, to go on filling
  fill s!"{base}/log" #[recordOf a 200]
  let length := (recordOf a 200).size.toUInt64
  save "over a log that reads" (← world s!"{base}/snap" (← Accounts.Shard.reopen s!"{base}/log" 0 7 length true) a)
  -- one whose index holds A, and whose log is a directory: every read of it fails (EISDIR)
  fill s!"{base}/log-dir" #[recordOf a 200]
  Sys.unlink (Accounts.Shard.path s!"{base}/log-dir" "accounts" 0)
  Sys.mkdir (Accounts.Shard.path s!"{base}/log-dir" "accounts" 0)
  save "over a log that cannot be read (EISDIR)" (← world s!"{base}/snap" (← Accounts.Shard.openRead s!"{base}/log-dir" 0 7) a)
