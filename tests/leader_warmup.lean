import Solana.LeaderSchedule

/-! The leader schedule extended across epoch turns on a cluster with warm-up epochs, as `deploy/local/cluster.sh`
makes one (8,192 slots an epoch, warm-up: epoch `e` before the first normal one, epoch 8 at slot 8,160, holds
`32 · 2^e` slots). Each epoch added from its `stakes-EPOCH.bin` (`LeaderSchedule.extendWith`) must cover the slots
the epoch schedule gives it, as Agave's `leader_schedule` does (over `get_slots_in_epoch`): not as many as the
epoch before it. Laid out with the epoch before's length, epoch 4 (slots 480 to 991) was cut at 735, its last
256 slots given epoch 5's schedule, and the table ended at 991, where epoch 5 should have begun. -/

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

/-- Each epoch's stakes a little different, so that each epoch's schedule is its own. -/
def stakesAt (epoch : UInt64) : Snapshot.EpochStakes :=
  stakesOf epoch #[5000000 + 100000 * epoch, 3000000, 2000000 + 50000 * epoch, 1000000]

def file (epoch : UInt64) : ByteArray := (stakesAt epoch).toBytes

/-- `cluster.sh`'s: 8,192 slots an epoch after the warm-up, epoch 8 the first normal one, from slot 8,160. -/
def warm : EpochSchedule.Schedule := ⟨8192, 8, 8160⟩

/-- Of the `count` slots from `from_`, how many have another leader in `a` than in `b`, and how many none in `a`. -/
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

def named (o : Option UInt64) : String := match o with
  | some e => s!"{e}"
  | none => "none"

def main : IO Unit := do
  -- what a snapshot in epoch 3 records: epoch 3's stakes (slots 224 to 479)
  let t := LeaderSchedule.tableOf warm #[stakesAt 3] 0
  let (low, high) := LeaderSchedule.covers t
  IO.println s!"from the snapshot: slots {low} to {high - 1}"
  -- then the files of epochs 4 to 9, as the executor leaves them at each turn (four at a time, as `extend` reads)
  let (a, wrongA) := LeaderSchedule.extendWith warm t 0 #[(0, file 4), (0, file 5), (0, file 6), (0, file 7)]
  let (b, wrongB) := LeaderSchedule.extendWith warm a 0 #[(0, file 8), (0, file 9), (2, ByteArray.empty)]
  IO.println s!"extended: slots {(LeaderSchedule.covers a).1} to {(LeaderSchedule.covers a).2 - 1}{if wrongA != "" then s!", {wrongA}" else ""}, then to {(LeaderSchedule.covers b).2 - 1}{if wrongB != "" then s!", {wrongB}" else ""}"
  -- each epoch where the epoch schedule puts it, and named by the slots in it
  for e in [3:10] do
    let first := warm.firstSlot e.toUInt64
    let slots := warm.length e.toUInt64
    let at_ := LeaderSchedule.epochAt b first
    let end_ := LeaderSchedule.epochAt b (first + slots - 1)
    IO.println s!"epoch {e}: slots {first} to {first + slots - 1} ({slots}); the table names epoch {named at_} at its first slot and {named end_} at its last"
  -- the same leaders as the schedules of all those epochs worked out at once from their stakes
  let mut all : Array Snapshot.EpochStakes := Array.emptyWithCapacity 7
  for e in [3:10] do
    all := all.push (stakesAt e.toUInt64)
  let whole := LeaderSchedule.tableOf warm all 0
  let (other, unknown) := differ b whole 224 (16352 + 8192 - 224)
  IO.println s!"slots 224 to 24543: {other} with another leader than the whole table, {unknown} with none"
  -- what the old extension gave slots 736 to 991 (epoch 5's schedule from 736, over 256 slots): wrong leaders
  let old := LeaderSchedule.entry (stakesAt 5) 736 256 0
  let (wrongly, _) := differ old whole 736 256
  IO.println s!"slots 736 to 991 by epoch 5's schedule laid out from 736: {wrongly} of 256 with another leader than epoch 4's"
  -- a table whose newest epoch is not where the epoch schedule puts it is not extended: it says so
  let off := LeaderSchedule.entry (stakesAt 4) 480 256 0
  let (c, wrongC) := LeaderSchedule.extendWith warm off 0 #[(0, file 5)]
  IO.println s!"a table of epoch 4 over slots 480 to 735: ends at {(LeaderSchedule.covers c).2 - 1}: {wrongC}"
  -- mainnet: 432,000 slots an epoch from slot 0, no warm-up
  let m := LeaderSchedule.tableOf EpochSchedule.mainnet #[stakesAt 900] 0
  let (d, wrongD) := LeaderSchedule.extendWith EpochSchedule.mainnet m 0 #[(0, file 901), (2, ByteArray.empty)]
  IO.println s!"mainnet: slots {(LeaderSchedule.covers d).1} to {(LeaderSchedule.covers d).2 - 1}{if wrongD != "" then s!", {wrongD}" else ""}"
