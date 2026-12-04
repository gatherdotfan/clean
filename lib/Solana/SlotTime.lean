import Double
import Encoding.Base58
import Solana.Wire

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

/-- Seconds in a year, as Agave counts them (`SECONDS_PER_YEAR`, 365.242199 · 24 · 60 · 60, a double). -/
def secondsPerYear : UInt64 := 0x417e1853dfe5c91d

/-- The regime a genesis starts its slots in, from its ticks per slot and a tick's length in nanoseconds
(Agave's `genesis_config_slot_params`): a slot lasts the two multiplied (`ns_per_slot`), and a year holds
`years_as_slots(1.0, …)`, seconds a year · (10⁹ / a tick's nanoseconds) / ticks a slot, in that order. -/
def ofGenesis (ticksPerSlot tickNs : UInt64) : Regime :=
  ⟨0, ticksPerSlot * tickNs,
    Double.div (Double.mul secondsPerYear (Double.div (Double.ofU64 1000000000) (Double.ofU64 tickNs))) (Double.ofU64 ticksPerSlot)⟩

/-- The offset after a map of accounts in a genesis (a count, then each: address, lamports, data with its
length, owner, executable, rent epoch), or `Wire.bad`. -/
def skipAccounts (b : ByteArray) (start : Nat) : Nat := Id.run do
  if start > b.size || start + 8 > b.size then
    return Wire.bad
  -- (each takes 89 bytes at least: no more of them than bytes)
  let n := (Wire.u64 b start).toNat
  if n > b.size then
    return Wire.bad
  let mut o := start + 8
  for _ in [0:n] do
    if o > b.size || o + 48 > b.size then
      return Wire.bad
    let len := (Wire.u64 b (o + 40)).toNat
    if len > b.size then
      return Wire.bad
    o := Wire.adv b o (48 + len + 41)
    if !Wire.ok o then
      return Wire.bad
  return o

/-- From a cluster's genesis (`genesis.bin` in an Agave ledger: Agave's `GenesisConfig`, bincode), "", its
ticks per slot and the regime its slots start in (`ofGenesis`); or why it cannot be read. After the creation
time come the accounts, the built-in programs (a name and an address each), the rewards pools, the ticks
per slot, a field unused, and the PoH settings, which begin with a tick's length (seconds, nanoseconds).
A genesis whose ticks or slots would last an hour or more, or no time at all, is refused. -/
def genesis (b : ByteArray) : String × UInt64 × Regime := Id.run do
  let o := skipAccounts b 8
  if !Wire.ok o then
    return ("its accounts run past its end", 0, legacy)
  if o > b.size || o + 8 > b.size then
    return ("it ends before its built-in programs", 0, legacy)
  -- (each takes 40 bytes at least: no more of them than bytes)
  let n := (Wire.u64 b o).toNat
  if n > b.size then
    return ("its built-in programs run past its end", 0, legacy)
  let mut p := o + 8
  for _ in [0:n] do
    if p > b.size || p + 8 > b.size then
      return ("its built-in programs run past its end", 0, legacy)
    let len := (Wire.u64 b p).toNat
    if len > b.size then
      return ("its built-in programs run past its end", 0, legacy)
    p := Wire.adv b p (8 + len + 32)
    if !Wire.ok p then
      return ("its built-in programs run past its end", 0, legacy)
  let q := skipAccounts b p
  if !Wire.ok q then
    return ("its rewards pools run past its end", 0, legacy)
  if q > b.size || q + 28 > b.size then
    return ("it ends before its PoH settings", 0, legacy)
  let ticks := Wire.u64 b q
  let secs := Wire.u64 b (q + 16)
  let nanos := Wire.u32 b (q + 24)
  if secs >= 3600 || nanos >= 1000000000 then
    return (s!"its ticks last {secs} s and {nanos} ns: refused", 0, legacy)
  let tickNs := secs * 1000000000 + nanos
  if ticks == 0 || tickNs == 0 || ticks > 3600000000000 / tickNs then
    return (s!"its slots of {ticks} ticks of {tickNs} ns: refused", 0, legacy)
  return ("", ticks, ofGenesis ticks tickNs)

/-- Whether a reduction no longer than `genesisNs` has taken effect by `slot` (Agave's
`any_slot_time_reduction_effective`, asked with the genesis's length). -/
def anyEffective (genesisNs slot : UInt64) (activated : Array (Option UInt64)) (slotsPerEpoch firstNormalEpoch firstNormalSlot : UInt64) :
    Bool := Id.run do
  for hi : i in [0:reductions.size] do
    let r := reductions[i]'hi.upper
    let a : Option UInt64 := if h : i < activated.size then activated[i] else none
    if r.2.1 <= genesisNs then
      match a with
      | some at_ =>
        if effective slotsPerEpoch firstNormalEpoch firstNormalSlot at_ <= slot then
          return true
      | none => pure ()
  return false

/-- The regimes as Agave rebuilds them from a bank restored at `restoredAt`, whose fields say slots last
`ns` and a year holds `perYear` (`snapshot_restore_slot_params_baseline`), on a cluster whose genesis starts
its slots in `genesis` (`ofGenesis`; `legacy` for mainnet, as for any cluster made with the defaults): from
the bank's fields, unless a reduction no longer than the genesis's slots has taken effect there already;
then from the genesis's. After a reduction is turned on later, at an epoch's first block, the same call
gives what Agave's `refresh_slot_params` keeps: the baseline does not move. -/
def restored (genesis : Regime) (ns perYear restoredAt : UInt64) (activated : Array (Option UInt64))
    (slotsPerEpoch firstNormalEpoch firstNormalSlot : UInt64) : Array Regime :=
  if anyEffective genesis.ns restoredAt activated slotsPerEpoch firstNormalEpoch firstNormalSlot then
    regimes { genesis with from_ := 0 } activated slotsPerEpoch firstNormalEpoch firstNormalSlot
  else regimes ⟨0, ns, perYear⟩ activated slotsPerEpoch firstNormalEpoch firstNormalSlot

/-- Mainnet's regimes: 400 ms from genesis, then 350, 300, 250 and 200 ms from the epochs 1,020, 1,024,
1,037 and 1,053. -/
def mainnet : Array Regime := #[legacy, ⟨440640000, 350000000, 0x41957f1756c8b439⟩,
  ⟨442368000, 300000000, 0x41991445e53f7cee⟩, ⟨447984000, 250000000, 0x419e1853dfe56042⟩,
  ⟨454896000, 200000000, 0x41a2cf346bef9db2⟩]

end SlotTime
