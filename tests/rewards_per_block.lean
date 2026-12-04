import Solana.Epoch
import Crypto.Sha256

/-! How many stake rewards one block pays, against Agave 4.3.2: `partitioned_epoch_rewards_stake_account_stores_per_block`
of the slot params in force at the epoch's first block (`runtime/src/slot_params.rs`: `LEGACY_SLOT_PARAMS` 4,096,
`SLOT_PARAMS_350MS` 3,584, `_300MS` 3,072, `_250MS` 2,560, `_200MS` 2,048; `genesis_baseline` takes the bank's own
setting, `MAX_PARTITIONED_REWARDS_PER_BLOCK` = 4,096, whatever the genesis's slot length; `bank.rs`:
`apply_partitioned_epoch_rewards_config_for_active_features`, `get_reward_distribution_num_blocks`). Before, replay
paid 2,048 to a block in every regime.

- **Every regime of mainnet's**, at its first slot and the slot before: 4,096 under 400 ms, then 3,584, 3,072,
  2,560 and 2,048.
- **A genesis of 200 ms**, no feature: Agave's baseline, 4,096, not the 200 ms table's 2,048.
- **A snapshot restored with 300 ms in force** (`SlotTime.restored`): the baseline is genesis's (400 ms,
  4,096) up to the reduction, then the table's.
- **The blocks** for 1,000,000 stake rewards on mainnet's schedule, in each regime, and where eight stake
  accounts fall among them (`Epoch.partition`, by the blockhash). -/

def mainnetSchedule : EpochSchedule.Schedule := ⟨432000, 0, 0⟩

def report (label : String) (rs : Array SlotTime.Regime) (slot : UInt64) : IO Unit :=
  let r := SlotTime.at_ rs slot
  IO.println s!"{label}: slot {slot}, {r.ns / 1000000} ms from {r.from_}: {Epoch.rewardsPerBlock r} to a block"

def main : IO Unit := do
  -- mainnet's regimes, around each change
  for slot in (#[0, 440639999, 440640000, 442367999, 442368000, 447983999, 447984000, 454895999, 454896000, 500000000] : Array UInt64) do
    report "mainnet" SlotTime.mainnet slot
  -- a genesis of 200 ms with no feature on: the baseline
  let short : Array SlotTime.Regime := SlotTime.regimes ⟨0, 200000000, 0x41a2cf346bef9db2⟩ #[none, none, none, none] 432000 0 0
  report "genesis 200 ms" short 1000000
  -- a genesis of 400 ms whose 350 ms feature was turned on in epoch 2: from epoch 3
  let turned : Array SlotTime.Regime := SlotTime.regimes SlotTime.legacy #[some 900000, none, none, none] 432000 0 0
  report "350 ms on in epoch 2" turned 1295999
  report "350 ms on in epoch 2" turned 1296000
  -- a snapshot at slot 5,000,000 with 300 ms in force (turned on in epoch 1): genesis's baseline, then 300 ms
  let restored := SlotTime.restored SlotTime.legacy 300000000 0x41991445e53f7cee 5000000 #[none, some 500000, none, none] 432000 0 0
  report "restored, 300 ms" restored 863999
  report "restored, 300 ms" restored 864000
  report "restored, 300 ms" restored 5000000
  -- the blocks for 1,000,000 rewards in each regime, and where eight stake accounts fall
  let seed := Sha256.hash "a blockhash".toUTF8
  for slot in (#[0, 440640000, 442368000, 447984000, 454896000] : Array UInt64) do
    let each := Epoch.rewardsPerBlock (SlotTime.at_ SlotTime.mainnet slot)
    let blocks := Epoch.rewardBlocks mainnetSchedule 1100 1000000 each
    let mut falls := ""
    for k in [0:8] do
      falls := falls ++ s!" {Epoch.partition seed (Sha256.hash s!"stake {k}".toUTF8) blocks}"
    IO.println s!"{each} to a block: 1,000,000 rewards over {blocks} blocks; eight accounts fall in:{falls}"
  -- few rewards and a short epoch: at least one block, at most a tenth of the epoch
  IO.println s!"1 reward: {Epoch.rewardBlocks mainnetSchedule 1100 1 (Epoch.rewardsPerBlock (SlotTime.at_ SlotTime.mainnet 0))} block(s)"
  IO.println s!"100,000,000 rewards: {Epoch.rewardBlocks mainnetSchedule 1100 100000000 (Epoch.rewardsPerBlock (SlotTime.at_ SlotTime.mainnet 0))} block(s)"
