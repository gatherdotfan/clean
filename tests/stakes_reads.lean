import Solana.LeaderSchedule

/-! The stakes of the epochs after a snapshot's, as the executor leaves them (`stakes-EPOCH.bin`) and the node
reads them for its leader schedule, its turbine tree and its staked validators (`LeaderSchedule.stakesFile`,
`LeaderSchedule.extendWith`): only from a file that is whole and of the epoch asked for. One cut short, damaged
or of another epoch is never read in part: the schedule is then not known past it, and it is said, rather than
worked out wrong. -/

def filled (n : Nat) (first fill : UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    b := b.push (if i == 0 then first else fill)
  return b

/-- A validator whose vote account, identity and fee collector begin with `k`, with `stake` (each part of it as
long as the turn writes it: 32 bytes a key, 48 the BLS key). -/
def voter (k : Nat) (stake : UInt64) : Snapshot.Voter :=
  ⟨filled 32 k.toUInt8 1, filled 32 k.toUInt8 2, stake, filled 48 7 7, filled 32 k.toUInt8 3, 5⟩

/-- An epoch's stakes as its turn works them out: these validators, and their total. -/
def stakesOf (epoch : UInt64) (stakes : Array UInt64) : Snapshot.EpochStakes := Id.run do
  let mut voters : Array Snapshot.Voter := Array.emptyWithCapacity stakes.size
  let mut total : UInt64 := 0
  for h : k in [0:stakes.size] do
    voters := voters.push (voter k stakes[k])
    total := total + stakes[k]
  return ⟨epoch, total, voters⟩

def file (epoch : UInt64) (stakes : Array UInt64) : ByteArray := (stakesOf epoch stakes).toBytes

def big : Array UInt64 := #[5000000, 3000000, 2000000, 1000000]

/-- Of the `count` slots from `from_`, how many have another leader in `a` than in `b`, and how many have none
known in `a`. -/
def differ (a b : ByteArray) (from_ : UInt64) (count : Nat) : Nat × Nat := Id.run do
  let mut other := 0
  let mut unknown := 0
  for k in [0:count] do
    let x := LeaderSchedule.leaderAt a (from_ + k.toUInt64)
    if x.size != 32 then
      unknown := unknown + 1
    else if x != LeaderSchedule.leaderAt b (from_ + k.toUInt64) then
      other := other + 1
  return (other, unknown)

def say (what : String) (r : String × Option Snapshot.EpochStakes) : IO Unit :=
  IO.println s!"{what}: {if r.1 != "" then s!"REFUSED: {r.1}" else match r.2 with
    | some s => s!"epoch {s.epoch}, {s.voters.size} validators, total {s.total}"
    | none => "none (the epoch has not turned)"}"

/-- Epochs of 100 slots from slot 0, so that epoch 6 is slots 600 to 699. -/
def hundred : EpochSchedule.Schedule := ⟨100, 0, 0⟩

def extended (what : String) (t : ByteArray) (files : Array (UInt64 × ByteArray)) : IO Unit := do
  let (out, wrong) := LeaderSchedule.extendWith hundred t 0 files
  let (low, high) := LeaderSchedule.covers out
  IO.println s!"{what}: slots {low} to {high - 1}{if wrong != "" then s!", then not known: {wrong}" else ""}"

def main : IO Unit := do
  let whole := file 7 big
  say "whole" (LeaderSchedule.stakesFile 7 0 whole)
  say "missing" (LeaderSchedule.stakesFile 7 2 ByteArray.empty)
  say "a directory" (LeaderSchedule.stakesFile 7 21 ByteArray.empty)
  say "empty" (LeaderSchedule.stakesFile 7 0 ByteArray.empty)
  say "cut inside a validator" (LeaderSchedule.stakesFile 7 0 (whole.extract 0 (whole.size - 50)))
  say "cut where a validator ends" (LeaderSchedule.stakesFile 7 0 (whole.extract 0 (16 + 160 * 3)))
  say "of another epoch" (LeaderSchedule.stakesFile 7 0 (file 6 big))
  say "a stake changed" (LeaderSchedule.stakesFile 7 0 (whole.extract 0 (16 + 64) ++ Wire.putU64 ByteArray.empty 4000000 ++ whole.extract (16 + 72) whole.size))
  -- a table of epoch 6 over slots 600 to 699, then what the files of the epochs after it add
  let t := LeaderSchedule.entry (stakesOf 6 big) 600 100 0
  extended "no file of epoch 7" t #[(2, ByteArray.empty)]
  extended "epoch 7 whole" t #[(0, whole), (2, ByteArray.empty)]
  extended "epochs 7 and 8 whole" t #[(0, whole), (0, file 8 #[1000000, 9000000]), (2, ByteArray.empty)]
  extended "epoch 7 cut where a validator ends" t #[(0, whole.extract 0 (16 + 160 * 3))]
  extended "epoch 7 whole, epoch 8 cut inside a validator" t #[(0, whole), (0, (file 8 big).extract 0 300)]
  extended "epoch 7 holding epoch 6's stakes" t #[(0, file 6 big)]
  extended "epoch 7 a directory" t #[(21, ByteArray.empty)]
  extended "epoch 7 with no validator" t #[(0, file 7 #[])]
  -- what a cut file would have given, read in part: another schedule for the same slots
  let cut := whole.extract 0 (16 + 160 * 3)
  let right := t ++ LeaderSchedule.entry (stakesOf 7 big) 700 100 0
  let wrongly := t ++ LeaderSchedule.entry (Snapshot.EpochStakes.ofBytes cut) 700 100 0
  let (other, _) := differ wrongly right 700 100
  IO.println s!"epoch 7 read in part from the cut file, as before: {other} of its 100 slots with another leader than the whole file gives"
  let (other, unknown) := differ (LeaderSchedule.extendWith hundred t 0 #[(0, cut)]).1 right 700 100
  IO.println s!"epoch 7 with the cut file now: {other} of its 100 slots with another leader, {unknown} with none known"
