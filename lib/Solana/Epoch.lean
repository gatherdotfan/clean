import Double
import Crypto.SipHash
import Solana.Alpenglow
import Solana.SlotTime
import Solana.EpochSchedule

/-!
# The end of an epoch

At each epoch's end the chain settles the epoch that ended: stake that was
warming up or cooling down moves on, every stake account is owed a share of
what its validator earned, and the next epoch is given its budget. These
are the calculations, as Agave makes them; `client/RunReplay.lean` applies
them to the accounts.
-/

namespace Epoch

/-- What a stake account says of its delegation. -/
structure Delegation where
  voter : ByteArray
  stake : UInt64
  activation : UInt64
  deactivation : UInt64
  /-- its validator's credits when it was last rewarded -/
  credits : UInt64
  deriving Inhabited

/-- Is this the data of a stake account that is delegated? -/
def delegated (data : ByteArray) : Bool := data.size >= 197 && Wire.u32 data 0 == 2

def delegation (data : ByteArray) : Delegation :=
  ⟨data.extract 124 156, Wire.u64 data 156, Wire.u64 data 164, Wire.u64 data 172, Wire.u64 data 188⟩

-- The stake history (the sysvar's data) is a count, then for each epoch, newest first: the epoch, and the
-- cluster's effective, activating and deactivating stake in it.

/-- Where the history's entry for `epoch` is, or 0. (An entry the history does not hold reads as zeros:
any place past its end stands for it.) -/
def past (history : ByteArray) (epoch : UInt64) : UInt64 :=
  let latest := Wire.u64 history 8
  if Wire.u64 history 0 == 0 || epoch > latest || latest - epoch >= Wire.u64 history 0 then 0
  else 8 + 32 * min (latest - epoch) history.size.toUInt64

/-- The history with one more epoch at its front (it keeps 512). -/
def historyWith (history : ByteArray) (epoch effective activating deactivating : UInt64) : ByteArray := Id.run do
  let count := (Wire.u64 history 0).toNat
  let kept := if count >= 512 then 511 else count
  let mut b := Wire.putU64 (ByteArray.emptyWithCapacity history.size) (kept + 1).toUInt64
  for v in #[epoch, effective, activating, deactivating] do
    b := Wire.putU64 b v
  b := history.copySlice 8 b b.size (32 * kept)
  return Fast.pushZeros b (history.size - b.size)

/-- The share of the cluster's effective stake, in percent, that may warm up or cool down on the way into
`epoch`: 25%, until the epoch the chain lowered it to 9% in (`from_`, Agave's `new_warmup_cooldown_rate_epoch`:
the epoch its feature `reduce_stake_warmup_cooldown` was turned on in), and 9% from then on. -/
def rate (epoch from_ : UInt64) : UInt64 := if epoch >= from_ then 9 else 25

/-- How much of `portion` may warm up or cool down in one epoch: its share of `percent`% of the cluster's
effective stake (`rate`). -/
def allowance (percent portion clusterPortion clusterEffective : UInt64) : UInt64 :=
  if clusterPortion == 0 then 0
  else if clusterPortion <= percent * clusterEffective / 100 then portion
  else Alpenglow.ratio (percent * portion) clusterEffective clusterPortion 100

/-- A delegation's stake in `epoch`: effective, activating and deactivating. Each epoch's step of warming up
or cooling down is at the `rate` of the epoch it steps into, by `rateFrom`, the first epoch at 9%. -/
def statusOf (dStake dActivation dDeactivation : UInt64) (epoch : UInt64) (history : ByteArray) (rateFrom : UInt64) : UInt64 × UInt64 × UInt64 := Id.run do
  let mut effective := dStake
  let mut activating : UInt64 := 0
  -- (an activation epoch of all ones marks the stake the chain began with: effective from the start)
  if dActivation == 0xFFFFFFFFFFFFFFFF then
    effective := dStake
  else if dActivation == dDeactivation || epoch < dActivation then
    effective := 0
  else if epoch == dActivation then
    effective := 0
    activating := dStake
  else if past history dActivation != 0 then
    -- warming up, epoch by epoch, as fast as the cluster's history allows
    let mut at_ := past history dActivation
    let mut before := dActivation
    effective := 0
    for _ in [0:513] do
      if at_ == 0 || Wire.u64 history (at_ + 16).toNat == 0 then
        break
      let newly := allowance (rate (before + 1) rateFrom) (dStake - effective) (Wire.u64 history (at_ + 16).toNat) (Wire.u64 history (at_ + 8).toNat)
      effective := effective + (if newly == 0 then 1 else newly)
      if effective >= dStake then
        effective := dStake
        break
      before := before + 1
      if before >= epoch || before >= dDeactivation then
        break
      at_ := past history before
    activating := dStake - effective
  if epoch < dDeactivation then
    return (effective, activating, 0)
  if epoch == dDeactivation then
    return (effective, 0, effective)
  -- cooling down the same way
  let mut at_ := past history dDeactivation
  if at_ == 0 then
    return (0, 0, 0)
  let mut before := dDeactivation
  for _ in [0:513] do
    if at_ == 0 || Wire.u64 history (at_ + 24).toNat == 0 then
      break
    let newly := allowance (rate (before + 1) rateFrom) effective (Wire.u64 history (at_ + 24).toNat) (Wire.u64 history (at_ + 8).toNat)
    effective := if newly >= effective then 0 else effective - (if newly == 0 then 1 else newly)
    before := before + 1
    if effective == 0 || before >= epoch then
      break
    at_ := past history before
  return (effective, 0, effective)

-- ------------------------------------------------------------------ rewards

/-- `statusOf` of a delegation. -/
def status (d : Delegation) (epoch : UInt64) (history : ByteArray) (rateFrom : UInt64) : UInt64 × UInt64 × UInt64 :=
  statusOf d.stake d.activation d.deactivation epoch history rateFrom

/-- What the end of an epoch means for one stake account, if anything (`due`): its reward, its
validator's commission on it, and the stake and credits it is left with. -/
structure Reward where
  due : Bool
  staker : UInt64
  commission : UInt64
  stake : UInt64
  credits : UInt64
  deriving Inhabited

/-- Is a delegation of `stake` still the `current` one once it is cut down to what the balance, less
the `minimum` the account must hold, can back? -/
def backed (current stake balance minimum : UInt64) : Bool :=
  (if balance < minimum then 0 else if stake < balance - minimum then stake else balance - minimum) == current

/-- The reward of a stake account for `epoch`, which has just ended. `effective` and `active` are its
stake in that epoch and whether any of it was effective or activating; `lamports` and `minimum` its
balance and what its size must hold; `admitted` whether its validator is one the next epoch admits, and
if so the validator's last entry of credits (its epoch, the credits, the credits before it; zeros if it
has none), `total` the stake delegated to the validator in the epoch, and `bps` its commission. Once the
chain leaves out inert stake (`inert`: SIMD-0599), a delegation with none of it effective or activating in
the epoch has no reward at all, not even one of nothing that notes its credits. -/
def rewardOf (dStake dActivation dCredits : UInt64) (epoch effective : UInt64) (active : Bool) (lamports minimum : UInt64) (admitted : Bool)
    (creditsEpoch earnedTo creditsBefore total bps : UInt64) (inert : Bool) : Reward := Id.run do
  if inert && !active then
    return ⟨false, 0, 0, dStake, dCredits⟩
  if !admitted then
    return ⟨active && !(backed dStake dStake lamports minimum), 0, 0, dStake, dCredits⟩
  let mut points : UInt64 := 0
  let mut seen := dCredits
  -- credits gone backwards, an epoch that paid nothing, or a stake made in this very epoch: no reward, but the credits are noted
  let mut forced := earnedTo < dCredits || dActivation == epoch
  if earnedTo < dCredits then
    seen := earnedTo
  else if earnedTo > dCredits && creditsEpoch == epoch then
    let earned := earnedTo - (if dCredits < creditsBefore then creditsBefore else dCredits)
    seen := earnedTo
    if earned != 0 && effective != 0 then
      if total == 0 then
        forced := true
      else
        points := Alpenglow.ratio earned effective total 1
  let paid := forced || points != 0 || (active && seen != dCredits)
  if forced then
    points := 0
  let staker := if bps >= 10000 then 0 else Alpenglow.ratio points (10000 - bps) 10000 1
  let stake := if dStake + staker < staker then 0xFFFFFFFFFFFFFFFF else dStake + staker
  if !paid && !(active && !(backed dStake stake (lamports + staker) minimum)) then
    return ⟨false, 0, 0, dStake, dCredits⟩
  return ⟨true, staker, points - staker, stake, if paid then seen else dCredits⟩

/-- `rewardOf` of a delegation. -/
def reward (d : Delegation) (epoch effective : UInt64) (active : Bool) (lamports minimum : UInt64) (admitted : Bool)
    (creditsEpoch earnedTo creditsBefore total bps : UInt64) (inert : Bool) : Reward :=
  rewardOf d.stake d.activation d.credits epoch effective active lamports minimum admitted creditsEpoch earnedTo creditsBefore total bps inert

/-- The 32-byte keys of `keys`, each of them once. -/
def distinct (keys : ByteArray) : ByteArray := Id.run do
  let mut size := 1024
  while size < keys.size / 16 do
    size := 2 * size
  -- a table of where each key seen so far is (its number plus one), found from eight of its bytes
  let mut table : Vector UInt64 size := Vector.replicate size 0
  let mut out := ByteArray.emptyWithCapacity keys.size
  for k in [0:keys.size / 32] do
    -- (the table is a power of two in size and never more than half full)
    let mut at_ := (Wire.u64 keys (32 * k + 8)).toNat
    for h : _j in [0:size] do
      at_ := at_ &&& (size - 1)
      let seen := table[at_]'(Wire.masked h.upper)
      if seen == 0 then
        table := table.set at_ (k + 1).toUInt64 (Wire.masked h.upper)
        out := keys.copySlice (32 * k) out out.size 32
        break
      if Wire.eqAt keys (32 * (seen - 1)).toNat keys (32 * k) 32 then
        break
      at_ := at_ + 1
  return out

/-- What `partition` divides among the blocks: the stake account `key` hashed with `seed`. It does not depend
on how many blocks there are, so it can be worked out before that is known. (A blockhash and an address of 32
bytes each are hashed where they lie, `SipHash.hash13Of64`.) -/
def partitionHash (seed key : ByteArray) : UInt64 :=
  if seed.size == 32 && key.size == 32 then SipHash.hash13Of64 0 0 seed 0 key 0
  else SipHash.hash13 0 0 (seed ++ key)

/-- `partitionHash seed (rows.extract at_ (at_ + 32))` for an address that lies whole in `rows`, read in place;
otherwise of what of it there is. -/
def partitionHashAt (seed rows : ByteArray) (at_ : Nat) : UInt64 :=
  if seed.size == 32 && 32 <= rows.size && at_ <= rows.size - 32 then SipHash.hash13Of64 0 0 seed 0 rows at_
  else if 32 <= rows.size && at_ <= rows.size - 32 then partitionHash seed (rows.extract at_ (rows.size - (rows.size - 32 - at_)))
  else partitionHash seed (rows.extract at_ rows.size)

/-- Which of `partitions` blocks pays the reward of the stake account `key`: the blocks are numbered from
the one after the epoch's first, whose parent's blockhash is `seed`. -/
def partition (seed key : ByteArray) (partitions : UInt64) : UInt64 :=
  Fast.mulHi partitions (partitionHash seed key)

/-- `partition seed (rows.extract at_ (at_ + 32)) partitions`, the address read in place (`SipHash.hash13Of64`)
when the seed is a blockhash's 32 bytes and the address lies whole in `rows`; else as `partition`. -/
def partitionAt (seed rows : ByteArray) (at_ : Nat) (partitions : UInt64) : UInt64 :=
  if seed.size == 32 && at_ + 32 <= rows.size then Fast.mulHi partitions (SipHash.hash13Of64 0 0 seed 0 rows at_)
  else partition seed (rows.extract at_ (at_ + 32)) partitions

-- ------------------------------------------------------------------- budget

/-- The years between two slots, as a double, under the regimes `rs` (`SlotTime`). -/
def years (rs : Array SlotTime.Regime) (start stop : UInt64) : UInt64 := SlotTime.years rs start stop

/-- Where inflation's years are counted from: the first slot of the epoch before the one inflation was
turned on in (`start`, `Features.inflationStart`), as rewards started to accrue then (Agave's
`inflation_start_slot_aligned_to_rewards`). On mainnet, full inflation was turned on in epoch 150, so this is
slot 64,368,000. -/
def inflationFrom (start slotsPerEpoch firstNormalEpoch firstNormalSlot : UInt64) : UInt64 :=
  let e := SlotTime.epochOf slotsPerEpoch firstNormalEpoch firstNormalSlot start
  SlotTime.firstSlot slotsPerEpoch firstNormalEpoch firstNormalSlot (if e == 0 then 0 else e - 1)

/-- The most epoch `epoch` can pay in rewards: the inflation rate at its first slot (which has fallen by
`taper` a year from `initial` since slot `from_`, `inflationFrom`, and stops at `terminal`), times the
supply, times the epoch's length in years, in double precision as the chain computes it (Agave's
`calculate_epoch_inflation_rewards`). The epoch's first slot and its length are the schedule's
(`get_first_slot_in_epoch`, `get_slots_in_epoch`), so a warm-up epoch is as short as it is; its length in
years is at the slot time of its first slot (`slots_per_year_for_epoch`). `inflation` is the snapshot
manifest's: initial, terminal, taper, the foundation's share and its term. -/
def budget (rs : Array SlotTime.Regime) (from_ : UInt64) (inflation : ByteArray) (schedule : EpochSchedule.Schedule)
    (epoch supply : UInt64) : UInt64 :=
  let first := schedule.firstSlot epoch
  let year := years rs from_ first
  let tapered := Double.mul (Wire.u64 inflation 0) (Double.pow (Double.sub 0x3FF0000000000000 (Wire.u64 inflation 16)) year)
  let total := if tapered > Wire.u64 inflation 8 then tapered else Wire.u64 inflation 8
  let rate := if year < Wire.u64 inflation 32 then Double.sub total (Double.mul total (Wire.u64 inflation 24)) else total
  let length := Double.div (Double.ofU64 (schedule.length epoch)) (SlotTime.perYearAt rs first)
  Double.toU64 (Double.mul (Double.mul rate (Double.ofU64 supply)) length)

/-- How many stake rewards one block pays (Agave's `partitioned_epoch_rewards_stake_account_stores_per_block`,
of the slot params in force at the epoch's first block, `runtime/src/slot_params.rs`). In the regime a run
starts in (from slot 0), Agave's baseline, 4,096 whatever the genesis's slot length: the baseline takes the
bank's own setting, `MAX_PARTITIONED_REWARDS_PER_BLOCK`, not the genesis's. A slot-time reduction never takes
effect at slot 0 (only from the first slot of an epoch after the one it was turned on in), so every later
regime is one of the reductions, and pays by its length: 3,584 at 350 ms, 3,072 at 300, 2,560 at 250 and
2,048 at 200. -/
def rewardsPerBlock (regime : SlotTime.Regime) : UInt64 :=
  if regime.from_ == 0 then 4096
  else if regime.ns == 350000000 then 3584
  else if regime.ns == 300000000 then 3072
  else if regime.ns == 250000000 then 2560
  else if regime.ns == 200000000 then 2048
  else 4096

/-- What each validator admitted to an epoch pays for it, burned, by the slot params in force at the epoch's
first block (Agave's `vat_to_burn_per_epoch`, SIMD-0357, `runtime/src/slot_params.rs`, v4.4.2): 1.6 SOL in the
regime a run starts in (the baseline keeps the legacy params' amount, whatever the genesis's slot length), then
by the length of the reduction in force: 1.4 SOL at 350 ms, 1.2 at 300, 1.0 at 250 and 0.8 at 200. A vote
account must hold this beside what keeps it rent-exempt to be admitted. -/
def admissionFee (regime : SlotTime.Regime) : UInt64 :=
  if regime.from_ == 0 then 1600000000
  else if regime.ns == 350000000 then 1400000000
  else if regime.ns == 300000000 then 1200000000
  else if regime.ns == 250000000 then 1000000000
  else if regime.ns == 200000000 then 800000000
  else 1600000000

/-- How many blocks pay an epoch's `rewards` stake rewards, `perBlock` to a block (Agave's
`get_reward_distribution_num_blocks`): one in a warm-up epoch; otherwise as many as they need, at least one
and no more than a tenth of a normal epoch's slots (at least one). -/
def rewardBlocks (schedule : EpochSchedule.Schedule) (epoch rewards perBlock : UInt64) : UInt64 :=
  if epoch < schedule.firstNormalEpoch then 1
  else
    let need := if perBlock == 0 then 1 else (rewards + perBlock - 1) / perBlock
    let most := max (schedule.slotsPerEpoch / 10) 1
    min (max need 1) most

end Epoch
