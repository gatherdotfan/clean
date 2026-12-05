import RunReplay
import Solana.SnapshotCheck

/-! The leader schedule epoch that replay writes into the Clock sysvar (`RunReplay.leaderEpochOf`), against
Agave's `EpochSchedule::get_leader_schedule_epoch` worked by hand: mainnet's schedule (432,000 slots, the
offset an epoch), a warm-up schedule, and schedules whose offset is not an epoch's length, where the epoch
after the slot's is wrong. And against the snapshot check's own reading of the same rule. -/

open RunReplay

def manifestOf (spe fne fns offset : UInt64) : Snapshot.Manifest :=
  let base := Snapshot.parse ByteArray.empty
  { base with slotsPerEpoch := spe, firstNormalEpoch := fne, firstNormalSlot := fns, leaderScheduleOffset := offset }

def main : IO Unit := do
  -- (slots an epoch, first normal epoch and slot, offset; the slot; Agave's answer)
  let cases : Array (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) := #[
    (432000, 0, 0, 432000, 478223999, 1107),
    (432000, 0, 0, 432000, 478224000, 1108),
    (8192, 8, 8160, 8192, 100, 3),
    (8192, 8, 8160, 8192, 8160, 9),
    (64, 0, 0, 0, 150, 2),
    (64, 0, 0, 32, 140, 2),
    (64, 0, 0, 32, 160, 3),
    (64, 0, 0, 128, 150, 4)]
  for c in cases do
    let spe := c.1
    let offset := c.2.2.2.1
    let slot := c.2.2.2.2.1
    let agave := c.2.2.2.2.2
    let m := manifestOf spe c.2.1 c.2.2.1 offset
    let ours := leaderEpochOf m slot
    let check := SnapshotCheck.leaderScheduleEpoch { m with slot := slot }
    IO.println s!"{spe} slots an epoch, offset {offset}, slot {slot} (epoch {epochOf m slot}): leader schedule epoch {ours}; Agave {agave}{if ours == agave && check == agave then "" else " DIFFERENT"}"
