import Solana.Wire

/-!
# Epochs, as the cluster's genesis lays them out

Agave's `EpochSchedule` (`solana-epoch-schedule`): epochs of `slotsPerEpoch` slots from
`firstNormalSlot`, which is epoch `firstNormalEpoch`. A genesis with warm-up epochs starts with short
ones: epoch `e` before the first normal one holds `32 · 2^e` slots, from slot `32 · (2^e − 1)`.
Mainnet has none: epochs of 432,000 slots from slot 0. The bank records the schedule (the snapshot's
manifest has it), so it is taken from there and not assumed.
-/

namespace EpochSchedule

structure Schedule where
  slotsPerEpoch : UInt64
  firstNormalEpoch : UInt64
  firstNormalSlot : UInt64
  deriving Inhabited

/-- Whether two schedules are the same. -/
def same (a b : Schedule) : Bool :=
  a.slotsPerEpoch == b.slotsPerEpoch && a.firstNormalEpoch == b.firstNormalEpoch && a.firstNormalSlot == b.firstNormalSlot

/-- Mainnet's: 432,000 slots an epoch, no warm-up. -/
def mainnet : Schedule := ⟨432000, 0, 0⟩

/-- The epoch `slot` is in (Agave's `get_epoch`). A schedule of no slots an epoch has only one. -/
def Schedule.epochOf (s : Schedule) (slot : UInt64) : UInt64 := Id.run do
  if slot >= s.firstNormalSlot then
    if s.slotsPerEpoch == 0 then
      return s.firstNormalEpoch
    return s.firstNormalEpoch + (slot - s.firstNormalSlot) / s.slotsPerEpoch
  -- (a warm-up epoch `e` ends at slot 32 · (2^(e+1) − 1))
  let mut e : UInt64 := 0
  for _ in [0:58] do
    if slot < 32 * (((1 : UInt64) <<< (e + 1)) - 1) then
      return e
    e := e + 1
  return e

/-- The first slot of `epoch` (Agave's `get_first_slot_in_epoch`). -/
def Schedule.firstSlot (s : Schedule) (epoch : UInt64) : UInt64 :=
  if epoch <= s.firstNormalEpoch && epoch < 58 then 32 * (((1 : UInt64) <<< epoch) - 1)
  else (epoch - s.firstNormalEpoch) * s.slotsPerEpoch + s.firstNormalSlot

/-- How many slots `epoch` has (Agave's `get_slots_in_epoch`). -/
def Schedule.length (s : Schedule) (epoch : UInt64) : UInt64 :=
  if epoch < s.firstNormalEpoch && epoch < 58 then (32 : UInt64) <<< epoch else s.slotsPerEpoch

/-- How far into its epoch `slot` is (Agave's slot index). -/
def Schedule.into (s : Schedule) (slot : UInt64) : UInt64 := slot - s.firstSlot (s.epochOf slot)

/-- Whether `slot` is in the last `n` slots of its epoch. -/
def Schedule.inLast (s : Schedule) (n slot : UInt64) : Bool := s.into slot + n >= s.length (s.epochOf slot)

/-- As the executor leaves it for the vote service: the three numbers, 24 bytes. -/
def toBytes (s : Schedule) : ByteArray :=
  Wire.putU64 (Wire.putU64 (Wire.putU64 (ByteArray.emptyWithCapacity 24) s.slotsPerEpoch) s.firstNormalEpoch) s.firstNormalSlot

/-- What `toBytes` wrote, if it is that: 24 bytes, of a schedule with slots in its epochs. -/
def ofBytes (b : ByteArray) : Option Schedule :=
  if b.size != 24 || Wire.u64 b 0 == 0 then none else some ⟨Wire.u64 b 0, Wire.u64 b 8, Wire.u64 b 16⟩

end EpochSchedule
