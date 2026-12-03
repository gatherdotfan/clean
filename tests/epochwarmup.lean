import Solana.Epoch
import Solana.LeaderSchedule
import Crypto.Sha256

/-! An epoch's rewards and leaders on a cluster with warm-up epochs, against Agave 4.3.2
(`runtime/src/bank.rs`: `calculate_epoch_inflation_rewards`, `epoch_duration_in_years`,
`slots_per_year_for_epoch`, `slot_in_year_for_inflation`; `partitioned_epoch_rewards/mod.rs`:
`get_reward_distribution_num_blocks`; `leader_schedule_utils.rs`: `leader_schedule`).

The schedule is `EpochSchedule::custom(8192, 8192, true)`, as the local cluster's genesis has it: epoch
`e` before the first normal one (8, from slot 8,160) holds `32 · 2^e` slots, from slot `32 · (2^e − 1)`.

- **The budget of an epoch** (`Epoch.budget`): Agave takes its first slot as the schedule's, and its
  length in years as its own slots (`get_slots_in_epoch`) at the slot time of that first slot. Taken as
  `epoch · slotsPerEpoch` and `slotsPerEpoch`, a warm-up epoch's budget was as if it were 8,192 slots
  long and started 8,192 slots in for each epoch before it; after warm-up the start was off by
  `8192 · 8 − 8160` slots. The expected numbers are Agave's formula, `(validator_rate · supply ·
  slots / slots_per_year) as u64`, worked out in double precision.
- **Mainnet** (no warm-up) gives what it gave.
- **The blocks that pay the stake rewards** (`Epoch.rewardBlocks`): one in a warm-up epoch; otherwise
  as many as 2,048 to a block needs, at least one and no more than a tenth of a normal epoch's slots,
  and at least one even when a tenth is none.
- **The leader schedule** has the warm-up epochs too, each over its own slots; the table skipped them,
  and named no leader for their slots. -/

def inflation : ByteArray :=
  Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 ByteArray.empty 0x3FB47AE147AE147B) 0x3F8EB851EB851EB8) 0x3FC3333333333333) 0) 0

def warm : EpochSchedule.Schedule := ⟨8192, 8, 8160⟩

def epochName : Option UInt64 → String
  | some e => toString e
  | none => "-"

def main : IO Unit := do
  let rs : Array SlotTime.Regime := #[SlotTime.legacy]
  let supply : UInt64 := 500000000000000000
  -- an epoch of warm-up, the first normal one, and one after it
  for e in (#[3, 7, 8, 9] : Array UInt64) do
    let now := Epoch.budget rs 0 inflation warm e supply
    let before := Epoch.budget rs 0 inflation ⟨8192, 0, 0⟩ e supply
    IO.println s!"epoch {e}: slots {warm.firstSlot e}..{warm.firstSlot e + warm.length e - 1}, budget {now} (taking {e} · 8192 and 8192 slots: {before})"
  -- years counted from a later slot, under two slot times: the epoch's length is at its first slot's
  let rs2 : Array SlotTime.Regime := #[SlotTime.legacy, ⟨16352, 200000000, 0x41a2cf346bef9db2⟩]
  IO.println s!"200 ms from epoch 9: epoch 8's budget {Epoch.budget rs2 224 inflation warm 8 supply}, epoch 9's {Epoch.budget rs2 224 inflation warm 9 supply}"
  -- mainnet, as before
  let main1099 := Epoch.budget SlotTime.mainnet 64368000 inflation EpochSchedule.mainnet 1099 638347057048434772
  IO.println s!"mainnet: budget of epoch 1099 {main1099}"

  -- the blocks that pay the stake rewards
  IO.println s!"reward blocks, warm-up epoch 3, 10,000 rewards: {Epoch.rewardBlocks warm 3 10000 2048}; epoch 7: {Epoch.rewardBlocks warm 7 10000 2048}"
  IO.println s!"reward blocks, epoch 9: none {Epoch.rewardBlocks warm 9 0 2048}, 2,048 {Epoch.rewardBlocks warm 9 2048 2048}, 2,049 {Epoch.rewardBlocks warm 9 2049 2048}, 10,000 {Epoch.rewardBlocks warm 9 10000 2048}, ten million {Epoch.rewardBlocks warm 9 10000000 2048}"
  IO.println s!"reward blocks, mainnet, 1.2 million: {Epoch.rewardBlocks EpochSchedule.mainnet 1100 1200000 2048}; epochs of 5 slots, 10,000: {Epoch.rewardBlocks ⟨5, 0, 0⟩ 4 10000 2048}"

  -- the leader schedule over the warm-up epochs and the first normal ones
  let mut voters : Array Snapshot.Voter := Array.emptyWithCapacity 3
  for k in [0:3] do
    voters := voters.push ⟨Sha256.hash s!"vote {k}".toUTF8, Sha256.hash s!"node {k}".toUTF8, (k + 1).toUInt64 * 100, ByteArray.empty, ByteArray.empty, 0⟩
  let mut stakes : Array Snapshot.EpochStakes := Array.emptyWithCapacity 10
  for e in [0:10] do
    stakes := stakes.push ⟨e.toUInt64, 600, voters⟩
  let m : Snapshot.Manifest := { (default : Snapshot.Manifest) with slotsPerEpoch := 8192, firstNormalEpoch := 8, firstNormalSlot := 8160, epochStakes := stakes }
  let table := LeaderSchedule.table m 0
  let mut line := ""
  for s in (#[0, 31, 32, 95, 96, 224, 479, 4063, 4064, 8159, 8160, 16351, 16352, 24543, 24544] : Array UInt64) do
    line := line ++ s!" {s}:{epochName (LeaderSchedule.epochAt table s)}"
  IO.println s!"the table's epochs, slot:epoch:{line}"
  let mut named := 0
  for s in [0:8160] do
    if (LeaderSchedule.leaderAt table s.toUInt64).size == 32 then
      named := named + 1
  IO.println s!"warm-up slots with a leader: {named} of 8160"
  -- each warm-up epoch is drawn as Agave draws it: over its own slots, four to a leader
  let before := (LeaderSchedule.entry ⟨0, 600, voters⟩ 0 32 0 ++ LeaderSchedule.entry ⟨1, 600, voters⟩ 32 64 0).size
  let e2 := LeaderSchedule.entry ⟨2, 600, voters⟩ (warm.firstSlot 2) (warm.length 2) 0
  IO.println s!"epoch 2's part is its own entry over 128 slots from slot 96: {e2 == table.extract before (before + e2.size)}"
