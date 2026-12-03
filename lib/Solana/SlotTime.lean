import Double
import Encoding.Base58

/-!
# How long a slot lasts

A cluster's slots last what its genesis says (ticks per slot times a tick's length): 400 ms on mainnet's.
Four features shortened them since, to 350, 300, 250 and 200 ms, each from the first slot of the epoch
after the one it was turned on in. The bank serializes the length in force (`ns_per_slot`, and the slots
in a year, `slots_per_year`). Agave keeps the history as a table (`SlotParamsArchive`,
`runtime/src/slot_params.rs`), and asks it whenever a span of slots is turned into time: the time a
footer's vote rewards are dated, the bounds on a block's clock, the length of an epoch in years. These
are the same, in the same order of operations.
-/

namespace SlotTime

/-- From slot `from_` on, a slot lasts `ns` nanoseconds, and a year holds `perYear` slots (a double). -/
structure Regime where
  from_ : UInt64
  ns : UInt64
  perYear : UInt64
  deriving Inhabited

/-- Agave's legacy regime: 400 ms, as every genesis made by default (mainnet's among them). -/
def legacy : Regime := ⟨0, 400000000, 0x4192cf346bef9db2⟩

/-- The features that shortened slots (Agave's `SLOT_TIME_REDUCTION_PARAMS`), in Agave's order, each with
the length and the slots a year it brings. -/
def reductions : Array (String × UInt64 × UInt64) := #[
  ("iBRL5RuWhw4yqaAZu96RUULHckHTZAoe2b77qaV38JZ", 350000000, 0x41957f1756c8b439),
  ("iBRLL3k18HST852F1Mf3Lv83waTNQmmqvKDxvYGwQFL", 300000000, 0x41991445e53f7cee),
  ("iBRLMc81UjRa8fn8A6eE8bJTnRbgQoPTynM51akENCV", 250000000, 0x419e1853dfe56042),
  ("iBRLjhJnkmDZgNoZRDMW11d8ZV7HvsL3vAyRjZB5npW", 200000000, 0x41a2cf346bef9db2)]

/-- The epoch a slot is in, as Agave's `EpochSchedule` says: with warm-up, the first epochs last 32, 64,
128, … slots up to the first normal one. -/
def epochOf (slotsPerEpoch firstNormalEpoch firstNormalSlot slot : UInt64) : UInt64 := Id.run do
  if slot >= firstNormalSlot then
    return if slotsPerEpoch == 0 then firstNormalEpoch else firstNormalEpoch + (slot - firstNormalSlot) / slotsPerEpoch
  -- (warm-up: epoch `e` starts at 32 · (2^e - 1))
  let mut e : UInt64 := 0
  for _ in [0:58] do
    if 32 * (((1 : UInt64) <<< (e + 1)) - 1) <= slot then
      e := e + 1
  return e

/-- The first slot of an epoch, as Agave's `EpochSchedule` says. -/
def firstSlot (slotsPerEpoch firstNormalEpoch firstNormalSlot epoch : UInt64) : UInt64 :=
  if epoch <= firstNormalEpoch then 32 * (((1 : UInt64) <<< (if epoch > 58 then 58 else epoch)) - 1)
  else (epoch - firstNormalEpoch) * slotsPerEpoch + firstNormalSlot

/-- The first slot of the epoch after the one `slot` is in: where a feature turned on at `slot` takes effect. -/
def effective (slotsPerEpoch firstNormalEpoch firstNormalSlot slot : UInt64) : UInt64 :=
  firstSlot slotsPerEpoch firstNormalEpoch firstNormalSlot (epochOf slotsPerEpoch firstNormalEpoch firstNormalSlot slot + 1)

/-- The regimes, in order of slot, the first from slot 0 (Agave's `SlotParamsArchive::new`): `baseline`,
then for each reduction turned on (at the slot in `activated`, one entry for each of `reductions`, `none`
if not), from the first slot of the epoch after (`effective`, by the epoch schedule given). A reduction
that would lengthen slots past the baseline's is passed over, and of the ones that take effect at once the
shortest wins. -/
def regimes (baseline : Regime) (activated : Array (Option UInt64)) (slotsPerEpoch firstNormalEpoch firstNormalSlot : UInt64) :
    Array Regime := Id.run do
  -- (from the 200 ms one back to the 350 ms one: each kept takes effect before those kept before it)
  let mut found : Array Regime := Array.emptyWithCapacity 4
  let mut earliest : UInt64 := 0xFFFFFFFFFFFFFFFF
  for hk : k in [0:reductions.size] do
    have : k < reductions.size := hk.upper
    let i := reductions.size - 1 - k
    let r := reductions[reductions.size - 1 - k]'(by omega)
    let a : Option UInt64 := if h : i < activated.size then activated[i] else none
    if r.2.1 <= baseline.ns then
      match a with
      | some at_ =>
        let e := effective slotsPerEpoch firstNormalEpoch firstNormalSlot at_
        if e < earliest then
          found := found.push ⟨e, r.2.1, r.2.2⟩
          earliest := e
      | none => pure ()
  -- (one taking effect at slot 0 takes the baseline's place)
  let mut out : Array Regime := Array.emptyWithCapacity (found.size + 1)
  if earliest != 0 then
    out := out.push { baseline with from_ := 0 }
  for hk : k in [0:found.size] do
    have : k < found.size := hk.upper
    out := out.push (found[found.size - 1 - k]'(by omega))
  return out

/-- The slot-time features' accounts, in the order of `reductions`. -/
def keys : Array ByteArray := Id.run do
  let mut out : Array ByteArray := Array.emptyWithCapacity reductions.size
  for r in reductions do
    out := out.push (Base58.decode r.1)
  return out

/-- The regime in force at `slot`. -/
def at_ (rs : Array Regime) (slot : UInt64) : Regime := Id.run do
  let mut r := if h : 0 < rs.size then rs[0] else legacy
  for x in rs do
    if x.from_ <= slot then
      r := x
  return r

/-- How long a slot lasts at `slot`, in nanoseconds. -/
def nsAt (rs : Array Regime) (slot : UInt64) : UInt64 := (at_ rs slot).ns

/-- The time slots `start` to `stop` take, both included, in nanoseconds (Agave's
`slot_range_duration_nanos`; nothing if `start` is after `stop`). -/
def span (rs : Array Regime) (start stop : UInt64) : UInt64 := Id.run do
  if start > stop then
    return 0
  let mut cursor := start
  let mut ns := nsAt rs start
  let mut total : UInt64 := 0
  for r in rs do
    if r.from_ > start && r.from_ <= stop then
      total := total + (r.from_ - cursor) * ns
      cursor := r.from_
      ns := r.ns
  return total + (stop - cursor + 1) * ns

/-- The slots a year holds at `slot` (a double). -/
def perYearAt (rs : Array Regime) (slot : UInt64) : UInt64 := (at_ rs slot).perYear

/-- The years from slot `start` to slot `stop` (not included), as a double (Agave's
`slot_range_duration_in_years`). -/
def years (rs : Array Regime) (start stop : UInt64) : UInt64 := Id.run do
  let mut cursor := start
  let mut duration : UInt64 := 0
  for r in rs do
    if r.from_ > start && r.from_ < stop then
      duration := Double.add duration (Double.div (Double.ofU64 (r.from_ - cursor)) (perYearAt rs cursor))
      cursor := r.from_
  return Double.add duration (Double.div (Double.ofU64 (stop - cursor)) (perYearAt rs cursor))

/-- The regimes as Agave rebuilds them from a bank restored at `restoredAt`, whose fields say slots last
`ns` and a year holds `perYear` (`snapshot_restore_slot_params_baseline`): from those, unless a reduction
was in force there already; then what came before it is genesis's, which for mainnet, as for any cluster
made with the defaults, is `legacy`. After a reduction is turned on later, at an epoch's first block, the
same call gives what Agave's `refresh_slot_params` keeps: the baseline does not move. -/
def restored (ns perYear restoredAt : UInt64) (activated : Array (Option UInt64)) (slotsPerEpoch firstNormalEpoch firstNormalSlot : UInt64) :
    Array Regime :=
  let reduced := regimes ⟨0, ns, perYear⟩ activated slotsPerEpoch firstNormalEpoch firstNormalSlot
  if (at_ reduced restoredAt).from_ == 0 then reduced
  else regimes legacy activated slotsPerEpoch firstNormalEpoch firstNormalSlot

/-- Mainnet's regimes: 400 ms from genesis, then 350, 300, 250 and 200 ms from the epochs 1,020, 1,024,
1,037 and 1,053. -/
def mainnet : Array Regime := #[legacy, ⟨440640000, 350000000, 0x41957f1756c8b439⟩,
  ⟨442368000, 300000000, 0x41991445e53f7cee⟩, ⟨447984000, 250000000, 0x419e1853dfe56042⟩,
  ⟨454896000, 200000000, 0x41a2cf346bef9db2⟩]

end SlotTime
