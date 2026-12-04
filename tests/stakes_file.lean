import Sys
import Solana.LeaderSchedule

/-! The stakes of the epochs after a snapshot's, read from the disk as the node reads them
(`LeaderSchedule.readStakes`, `LeaderSchedule.extend`): a file that is not there is an epoch not turned yet;
one that cannot be read, is cut short or damaged, or holds another epoch's stakes is never read in part, and
the schedule then stops before it, with what is wrong. -/

def dir : String := "build/tests/stakes-tmp"

def rmdir (path : String) : IO Unit := do
  let c := path.toUTF8.push 0
  let _ ← Sys.syscall 84 (Unsafe.addr c + 24) 0 0 0 0 0

def filled (n : Nat) (first fill : UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    b := b.push (if i == 0 then first else fill)
  return b

def voter (k : Nat) (stake : UInt64) : Snapshot.Voter :=
  ⟨filled 32 k.toUInt8 1, filled 32 k.toUInt8 2, stake, filled 48 7 7, filled 32 k.toUInt8 3, 5⟩

def stakesOf (epoch : UInt64) (stakes : Array UInt64) : Snapshot.EpochStakes := Id.run do
  let mut voters : Array Snapshot.Voter := Array.emptyWithCapacity stakes.size
  let mut total : UInt64 := 0
  for h : k in [0:stakes.size] do
    voters := voters.push (voter k stakes[k])
    total := total + stakes[k]
  return ⟨epoch, total, voters⟩

def big : Array UInt64 := #[5000000, 3000000, 2000000, 1000000]

def path (epoch : UInt64) : String := s!"{dir}/stakes-{epoch}.bin"

def clear : IO Unit := do
  for e in [7:10] do
    Sys.unlink (path e.toUInt64)
    rmdir (path e.toUInt64)

def read (what : String) (epoch : UInt64) : IO Unit := do
  let (wrong, got) ← LeaderSchedule.readStakes dir epoch
  IO.println s!"{what}: {if wrong != "" then s!"REFUSED: {wrong}" else match got with
    | some s => s!"epoch {s.epoch}, {s.voters.size} validators, total {s.total}"
    | none => "none (the epoch has not turned)"}"

/-- Epochs of 100 slots from slot 0, so that epoch 6 is slots 600 to 699. -/
def hundred : EpochSchedule.Schedule := ⟨100, 0, 0⟩

def extended (what : String) (t : ByteArray) : IO Unit := do
  let (out, wrong) ← LeaderSchedule.extend hundred t dir 0
  let (low, high) := LeaderSchedule.covers out
  IO.println s!"{what}: slots {low} to {high - 1}{if wrong != "" then s!", then not known: {wrong}" else ""}"

def main : IO Unit := do
  Sys.mkdir "build"
  Sys.mkdir "build/tests"
  Sys.mkdir dir
  clear
  let t := LeaderSchedule.entry (stakesOf 6 big) 600 100 0
  let whole := (stakesOf 7 big).toBytes
  read "no stakes-7.bin" 7
  extended "the schedule, with none" t
  let _ ← Sys.writeFileAtomic (path 7) whole
  read "stakes-7.bin as the turn writes it" 7
  extended "the schedule, with it" t
  let _ ← Sys.writeFileAtomic (path 8) (stakesOf 8 #[1000000, 9000000]).toBytes
  extended "the schedule, with stakes-8.bin too" t
  let _ ← Sys.writeFileAtomic (path 7) (whole.extract 0 (16 + 160 * 3))
  read "stakes-7.bin cut where a validator ends" 7
  extended "the schedule, with it" t
  let _ ← Sys.writeFileAtomic (path 7) (whole.extract 0 333)
  read "stakes-7.bin cut inside a validator" 7
  let _ ← Sys.writeFileAtomic (path 7) (stakesOf 6 big).toBytes
  read "stakes-7.bin holding epoch 6's stakes" 7
  let _ ← Sys.writeFileAtomic (path 7) ByteArray.empty
  read "stakes-7.bin empty" 7
  Sys.unlink (path 7)
  Sys.mkdir (path 7)
  read "a directory where stakes-7.bin goes" 7
  extended "the schedule, with it" t
  clear
