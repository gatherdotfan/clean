import Sys
import Crypto.ChaCha
import Solana.Snapshot
import Solana.Resume
import Solana.EpochSchedule

/-!
# The leader schedule

Which validator produces which slot is not announced; every node computes
it. For each epoch, the validators with stake are put in order (most stake
first, ties by vote address), and a generator seeded with the epoch's
number picks one of them, with probability proportional to stake, for each
run of four slots.

The stakes that count for an epoch are fixed one epoch earlier, and a
snapshot's manifest carries them for the epochs around it.
-/

namespace LeaderSchedule

/-- Slots a leader gets in a row. -/
def run : Nat := 4

/-- The high and low halves of a 64 × 64-bit product. -/
def wide (x y : UInt64) : UInt64 × UInt64 :=
  let x0 := x &&& 0xFFFFFFFF
  let x1 := x >>> 32
  let y0 := y &&& 0xFFFFFFFF
  let y1 := y >>> 32
  let low := x0 * y0
  let mid1 := x1 * y0 + (low >>> 32)
  let mid2 := x0 * y1 + (mid1 &&& 0xFFFFFFFF)
  (x1 * y1 + (mid1 >>> 32) + (mid2 >>> 32), (mid2 <<< 32) ||| (low &&& 0xFFFFFFFF))

/-- A number below `range`, each equally likely: the top half of a random
number times `range`, drawn again in the rare case that would favour some
values. -/
def below (r0 : ChaCha.Rng) (range : UInt64) : UInt64 × ChaCha.Rng := Id.run do
  let max : UInt64 := 0xFFFFFFFFFFFFFFFF
  let zone := max - (max - range + 1) % range
  let mut r := r0
  for _ in [0:1000] do
    let (x, next) := r.next64
    r := next
    let (high, low) := wide x range
    if low <= zone then
      return (high, r)
  return (0, r)

/-- True when `a` sorts before `b`: more stake first, and among equals the greater vote address first. -/
def before (a b : Snapshot.Voter) : Bool := Id.run do
  if a.stake != b.stake then
    return a.stake > b.stake
  if h : a.vote.size < 32 ∨ b.vote.size < 32 then
    return false
  else
  for hi : i in [0:32] do
    have : i < 32 := hi.upper
    let x := a.vote[i]'(by omega)
    let y := b.vote[i]'(by omega)
    if x != y then
      return x > y
  return false

/-- The voters in schedule order, each once. -/
def sorted (voters : Array Snapshot.Voter) : Array Snapshot.Voter := Id.run do
  -- merge sort, bottom up
  let mut a := voters
  let mut width := 1
  while width < a.size do
    let mut merged : Array Snapshot.Voter := Array.emptyWithCapacity a.size
    let mut start := 0
    while start < a.size do
      let mid := min (start + width) a.size
      let stop := min (start + 2 * width) a.size
      let mut i := start
      let mut j := mid
      repeat
        if h : i < mid ∧ j < stop then
          let x := a[i]'(by omega)
          let y := a[j]'(by omega)
          if before y x then
            merged := merged.push y
            j := j + 1
          else
            merged := merged.push x
            i := i + 1
        else
          break
      repeat
        if h : i < mid then
          merged := merged.push (a[i]'(by omega))
          i := i + 1
        else
          break
      repeat
        if h : j < stop then
          merged := merged.push (a[j]'(by omega))
          j := j + 1
        else
          break
      start := stop
    a := merged
    width := width * 2
  -- the same vote address with the same stake counts once
  let mut out : Array Snapshot.Voter := Array.emptyWithCapacity a.size
  for v in a do
    let p := if h : 0 < out.size then out[out.size - 1]'(by omega) else v
    if out.size == 0 || p.stake != v.stake || p.vote != v.vote then
      out := out.push v
  return out

/-- The schedule of an epoch of `slots` slots: for each run of four slots, the index of its leader in `sorted voters`. -/
def draw (voters : Array Snapshot.Voter) (epoch : UInt64) (slots repeat_ : Nat) : Array Nat := Id.run do
  let order := sorted voters
  if order.size == 0 then
    return Array.emptyWithCapacity 0
  -- running totals of stake; a draw below the total picks the first voter whose running total exceeds it
  let mut totals : Array UInt64 := Array.emptyWithCapacity order.size
  let mut total : UInt64 := 0
  for v in order do
    total := total + v.stake
    totals := totals.push total
  if total == 0 then
    return Array.emptyWithCapacity 0
  let mut seed := ByteArray.emptyWithCapacity 32
  for i in [0:32] do
    seed := seed.push (if i < 8 then (epoch >>> (8 * i).toUInt64).toUInt8 else 0)
  let mut rng := ChaCha.Rng.seeded seed 20
  let mut out : Array Nat := Array.emptyWithCapacity (slots / repeat_)
  for _ in [0:slots / repeat_] do
    let (chosen, next) := below rng total
    rng := next
    -- the first of the running totals (all but the last) that is greater than the number drawn
    let mut low := 0
    let mut high := order.size - 1
    while low < high do
      let mid := high - (high - low + 1) / 2 -- the middle, rounded down
      if (if h : mid < totals.size then totals[mid] <= chosen else false) then
        low := mid + 1
      else
        high := mid
    out := out.push low
  return out

-- A table of schedules, for handing to other processes: for each epoch,
--   epoch, first slot, number of slots, number of leaders (8 bytes each),
--   the leaders' identities (32 bytes each, in schedule order),
--   and two bytes for each whole run of four slots: which of them leads it (`leaderAt` wraps the slots
--   of a last run cut short round to the first, as Agave does).

/-- One epoch's part of a table: its schedule over the `slots` slots from `first`, from its stakes. `what`
chooses what is kept for each leader: 0 its identity, 1 its vote account, 2 the address that collects its
block fees. -/
def entry (e : Snapshot.EpochStakes) (first slots : UInt64) (what : Nat) : ByteArray := Id.run do
  let order := sorted e.voters
  if order.size == 0 || order.size >= 65536 then
    return ByteArray.empty
  let picks := draw e.voters e.epoch slots.toNat run
  if picks.size == 0 then
    return ByteArray.empty
  let mut t := Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (ByteArray.emptyWithCapacity 300000) e.epoch) first) slots) order.size.toUInt64
  for v in order do
    t := t ++ (if what == 1 then v.vote else if what == 2 && v.collector.size == 32 then v.collector else v.node)
  for p in picks do
    t := Wire.putU16 t p.toUInt64
  return t

/-- The schedules of the epochs of `stakes`, each over its slots as the cluster's
epoch schedule lays them out: a warm-up epoch as short as it is (Agave's `leader_schedule`, over
`get_slots_in_epoch`). -/
def tableOf (schedule : EpochSchedule.Schedule) (stakes : Array Snapshot.EpochStakes) (what : Nat) : ByteArray := Id.run do
  let mut t := ByteArray.emptyWithCapacity 1200000
  for e in stakes do
    if schedule.slotsPerEpoch != 0 then
      t := t ++ entry e (schedule.firstSlot e.epoch) (schedule.length e.epoch) what
  return t

/-- The cluster's epoch schedule, as the manifest's bank records it. -/
def epochsOf (m : Snapshot.Manifest) : EpochSchedule.Schedule := ⟨m.slotsPerEpoch, m.firstNormalEpoch, m.firstNormalSlot⟩

/-- The schedules of every epoch whose stakes the manifest records (`tableOf`). -/
def table (m : Snapshot.Manifest) (what : Nat) : ByteArray :=
  tableOf (epochsOf m) m.epochStakes what

/-- The identity that leads `slot` according to the table, or nothing if the table does not cover the slot. -/
def leaderAt (t : ByteArray) (slot : UInt64) : ByteArray := Id.run do
  let mut o := 0
  while t.size >= 32 && o <= t.size - 32 do
    let first := Wire.u64 t (o + 8)
    let slots := Wire.u64 t (o + 16)
    let picks := Wire.skipN t (o + 32) (Wire.u64 t (o + 24)) 32
    if slot >= first && slot < first + slots then
      -- the epoch has one leader for each whole run of four slots (`draw`), and Agave finds a slot's as
      -- `slot_index % num_slots / repeat`, `num_slots` being those runs' slots: the slots of a last run cut
      -- short (an epoch not a multiple of four long) wrap round to the epoch's first leader
      let whole := slots / run.toUInt64 * run.toUInt64
      if whole == 0 then
        return ByteArray.empty
      let which := (Wire.u16 t (Wire.skipN t picks ((slot - first) % whole / run.toUInt64) 2)).toNat
      return t.extract (o + 32 + 32 * which) (o + 64 + 32 * which)
    o := Wire.skipN t picks (slots / run.toUInt64) 2
  return ByteArray.empty

/-- The epoch of `slot`, as the part of the table that covers it names it (`none` if no part does): the
table's epochs are laid out as the bank's schedule has them, so this needs no epoch length of its own. -/
def epochAt (t : ByteArray) (slot : UInt64) : Option UInt64 := Id.run do
  let mut o := 0
  while t.size >= 32 && o <= t.size - 32 do
    let first := Wire.u64 t (o + 8)
    let slots := Wire.u64 t (o + 16)
    if slot >= first && slot < first + slots then
      return some (Wire.u64 t o)
    o := Wire.skipN t (Wire.skipN t (o + 32) (Wire.u64 t (o + 24)) 32) (slots / run.toUInt64) 2
  return none

/-- The first slot and the slot after the last that the table covers (0 and 0 if it is empty). -/
def covers (t : ByteArray) : UInt64 × UInt64 := Id.run do
  let mut o := 0
  let mut low : UInt64 := 0
  let mut high : UInt64 := 0
  while t.size >= 32 && o <= t.size - 32 do
    let first := Wire.u64 t (o + 8)
    let slots := Wire.u64 t (o + 16)
    if low == 0 || first < low then
      low := first
    if first + slots > high then
      high := first + slots
    o := Wire.skipN t (Wire.skipN t (o + 32) (Wire.u64 t (o + 24)) 32) (slots / run.toUInt64) 2
  return (low, high)

/-- The newest epoch the table holds: its number, first slot and length (zeros if it holds none). -/
def last (t : ByteArray) : UInt64 × UInt64 × UInt64 := Id.run do
  let mut o := 0
  let mut found : UInt64 × UInt64 × UInt64 := (0, 0, 0)
  while t.size >= 32 && o <= t.size - 32 do
    let slots := Wire.u64 t (o + 16)
    if found.2.2 == 0 || Wire.u64 t o > found.1 then
      found := (Wire.u64 t o, Wire.u64 t (o + 8), slots)
    o := Wire.skipN t (Wire.skipN t (o + 32) (Wire.u64 t (o + 24)) 32) (slots / run.toUInt64) 2
  return found

/-- The largest `stakes-EPOCH.bin` read (16 MiB, some 100,000 validators). -/
def stakesMost : Nat := 0x1000000

/-- An epoch's stakes from `stakes-{epoch}.bin` as `Sys.readFileOrWhy` read it (asked for one byte more than
`stakesMost`), judged as replay judges it when it goes on (`Resume.stakesOf`): the stakes, if the file is whole
and holds `epoch`'s; none, and nothing wrong, if there is no such file (the epoch has not turned yet); none, and
what is wrong, if it cannot be read, is cut short or damaged, or holds another epoch's stakes. Never the stakes
of part of a file, or of another epoch: those would give a wrong leader schedule, or a wrong turbine tree. -/
def stakesFile (epoch why : UInt64) (file : ByteArray) : String × Option Snapshot.EpochStakes :=
  let (wrong, there) := Resume.stakesOf epoch why file stakesMost
  if wrong != "" then (wrong, none)
  else if !there then ("", none)
  else ("", some (Snapshot.EpochStakes.ofBytes file))

/-- The stakes of `epoch` the executor left in `dir` (`stakesFile`). -/
def readStakes (dir : String) (epoch : UInt64) : IO (String × Option Snapshot.EpochStakes) := do
  let (why, file) ← Sys.readFileOrWhy s!"{dir}/stakes-{epoch}.bin" (stakesMost + 1)
  return stakesFile epoch why file

/-- The stakes of `epoch` among `known` (a snapshot manifest's `epochStakes`), if it records them. -/
def inSnapshot (known : Array Snapshot.EpochStakes) (epoch : UInt64) : Option Snapshot.EpochStakes := Id.run do
  for e in known do
    if e.epoch == epoch then
      return some e
  return none

/-- The stakes a shred of a slot of `epoch` is passed on by, as Agave's retransmit takes them
(`turbine/src/cluster_nodes.rs`, `ClusterNodesCache::get`: the slot's own epoch, and `Bank::epoch_staked_nodes`
of it, the bank's `epoch_stakes`): those the snapshot records (`known`, its manifest's `epochStakes`, which are
the bank's `epoch_stakes`), else those the executor left for it when its turn came (`stakesFile`, from `why` and
`file`, as `Sys.readFileOrWhy` read `stakes-{epoch}.bin`). The snapshot's come first: the epochs it records
have no file, and for one that had both they are the same stakes, fixed when the epoch's schedule was. -/
def treeStakes (known : Array Snapshot.EpochStakes) (epoch why : UInt64) (file : ByteArray) : String × Option Snapshot.EpochStakes :=
  match inSnapshot known epoch with
  | some e => ("", some e)
  | none => stakesFile epoch why file

/-- `treeStakes`, reading the executor's file in `dir` only when the snapshot does not record the epoch. -/
def readTreeStakes (known : Array Snapshot.EpochStakes) (dir : String) (epoch : UInt64) : IO (String × Option Snapshot.EpochStakes) := do
  match inSnapshot known epoch with
  | some e => return ("", some e)
  | none => readStakes dir epoch

/-- `t` with the schedules of the epochs after its newest added, from `files`: `stakes-EPOCH.bin` of each of the
epochs after it in turn, as `Sys.readFileOrWhy` read it (why it could not be, and its bytes). Each epoch is laid
out as the cluster's epoch `schedule` has it (the bank's, from the snapshot's manifest): from its own first slot,
over its own number of slots (Agave's `leader_schedule`, over `get_slots_in_epoch`), so a warm-up epoch is twice
as long as the one before it, not as long. It stops at the first file that is not there, and at the first that is
not whole (`stakesFile`) or gives no schedule, and then says what is wrong ("" if nothing): the schedule is then
not known past it, rather than worked out wrong. It stops too, and says so, if the table's newest epoch is not
where `schedule` puts it: the two would then not be the same cluster's. -/
def extendWith (schedule : EpochSchedule.Schedule) (t : ByteArray) (what : Nat) (files : Array (UInt64 × ByteArray)) : ByteArray × String := Id.run do
  let mut out := t
  if schedule.slotsPerEpoch == 0 then
    return (out, "")
  for f in files do
    let (epoch, first, slots) := last out
    if slots == 0 then
      return (out, "")
    if first != schedule.firstSlot epoch || slots != schedule.length epoch then
      return (out, s!"the leader schedule's epoch {epoch} (slots {first} to {first + slots - 1}) is not where the epoch schedule puts it (slots {schedule.firstSlot epoch} to {schedule.firstSlot epoch + schedule.length epoch - 1})")
    let (wrong, got) := stakesFile (epoch + 1) f.1 f.2
    match got with
    | none => return (out, wrong)
    | some stakes =>
      let e := entry stakes (schedule.firstSlot (epoch + 1)) (schedule.length (epoch + 1)) what
      if e.size == 0 then
        return (out, s!"stakes-{epoch + 1}.bin gives no leader schedule ({stakes.voters.size} validators)")
      out := out ++ e
  return (out, "")

/-- The table with the schedules of the epochs after its newest whose stakes are in `dir`, as the executor
leaves them at each epoch's turn (`stakes-EPOCH.bin`): a node that runs for days goes on knowing who leads.
Each laid out as the epoch `schedule` has it (`extendWith`). With what is wrong with the first file that stops
it ("" if none: there is none further yet), as `extendWith` says; the caller reports it, as the schedule is then
not known past it. -/
def extend (schedule : EpochSchedule.Schedule) (t : ByteArray) (dir : String) (what : Nat) : IO (ByteArray × String) := do
  let (epoch, _, slots) := last t
  if slots == 0 then
    return (t, "")
  let mut files : Array (UInt64 × ByteArray) := Array.emptyWithCapacity 4
  for k in [0:4] do
    let (why, file) ← Sys.readFileOrWhy s!"{dir}/stakes-{epoch + 1 + k.toUInt64}.bin" (stakesMost + 1)
    files := files.push (why, file)
    if why != 0 then
      break
  return extendWith schedule t what files

end LeaderSchedule
