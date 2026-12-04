import Solana.SlotTime
import Solana.Epoch
import Solana.Wire

/-! How long a genesis made its slots, when a snapshot is restored after a slot-time feature took effect
(`SlotTime.restored`, Agave's `snapshot_restore_slot_params_baseline`). Agave then counts the slots before
the feature at the genesis's own length (`genesis_config_slot_params`: a tick's length times the ticks a
slot), not at 400 ms.

Before, the client took 400 ms whatever the genesis. On the local cluster (`deploy/local/cluster.sh`: 64
ticks of 3.125 ms, 200 ms slots from slot 0, warm-up epochs), restored from a snapshot at slot 216, it
counted slots 0 to 31 at 400 ms: the inflation's years ran to slot 224 as if 256 slots of 200 ms had gone,
and epoch 3's vote-reward budget came out 61,777,034,287 lamports where Agave's is 61,777,038,756. The bank
hash of slot 224 differed. (Replayed with `--genesis`, the run's blocks 217 to 226 all match: the budget is
Agave's.) -/

def describe (rs : Array SlotTime.Regime) : String := Id.run do
  let mut out := ""
  for r in rs do
    out := out ++ s!"[from {r.from_}: {r.ns / 1000000} ms] "
  return out

def u64 (n : UInt64) : ByteArray := Wire.putU64 ByteArray.empty n

/-- A genesis as Agave writes `genesis.bin` (bincode), as far as the PoH settings: one account, one built-in
program, no rewards pools, `ticks` ticks of `secs` seconds and `nanos` nanoseconds; then the rest. -/
def genesisFile (ticks secs : UInt64) (nanos : UInt32) : ByteArray := Id.run do
  let mut key := ByteArray.empty
  for _ in [0:32] do
    key := key.push 7
  let mut b := u64 1700000000
  -- the accounts: one, of 5 bytes
  b := b ++ u64 1 ++ key ++ u64 1000 ++ u64 5 ++ "abcde".toUTF8 ++ key ++ ByteArray.empty.push 0 ++ u64 0
  -- the built-in programs: one, named
  b := b ++ u64 1 ++ u64 6 ++ "system".toUTF8 ++ key
  -- the rewards pools: none
  b := b ++ u64 0
  -- ticks a slot, a field unused, a tick's length, then the rest of the PoH settings and of the genesis
  b := b ++ u64 ticks ++ u64 0 ++ u64 secs ++ Wire.putU32 ByteArray.empty nanos.toUInt64 ++ (ByteArray.empty.push 0).push 0 ++ u64 0
  return b

def readOf (b : ByteArray) : String :=
  let (wrong, ticks, r) := SlotTime.genesis b
  if wrong != "" then s!"refused: {wrong}" else s!"{ticks} ticks a slot, slots of {r.ns} ns, {r.perYear} slots a year (bits)"

def main : IO Unit := do
  -- reading a genesis: the local cluster's, and one like mainnet's (whose regime is `legacy`, exactly)
  let local_ := genesisFile 64 0 3125000
  IO.println s!"local cluster's genesis: {readOf local_}"
  IO.println s!"  its year is the 200 ms feature's: {(SlotTime.genesis local_).2.2.perYear == 0x41a2cf346bef9db2}"
  let mainnetLike := genesisFile 64 0 6250000
  IO.println s!"a genesis like mainnet's is legacy: {(SlotTime.genesis mainnetLike).2.2.ns == SlotTime.legacy.ns && (SlotTime.genesis mainnetLike).2.2.perYear == SlotTime.legacy.perYear}"
  IO.println s!"a 300 ms genesis: {readOf (genesisFile 64 0 4687500)}"
  IO.println s!"cut short: {readOf (local_.extract 0 (local_.size - 20))}"
  IO.println s!"cut in its accounts: {readOf (local_.extract 0 60)}"
  IO.println s!"ticks of no time: {readOf (genesisFile 64 0 0)}"
  IO.println s!"ticks of an hour: {readOf (genesisFile 64 3600 0)}"
  IO.println s!"no ticks a slot: {readOf (genesisFile 0 0 3125000)}"
  -- the local cluster: warm-up epochs (`EpochSchedule::custom(8192, 8192, true)`), every slot-time feature on
  -- from genesis (so 200 ms from slot 32, epoch 1's first), restored from a snapshot at slot 216 whose bank
  -- says 200 ms
  let genesis := (SlotTime.genesis local_).2.2
  let on : Array (Option UInt64) := #[some 0, some 0, some 0, some 0]
  let now := SlotTime.restored genesis 200000000 0x41a2cf346bef9db2 216 on 8192 8 8160
  let before := SlotTime.restored SlotTime.legacy 200000000 0x41a2cf346bef9db2 216 on 8192 8 8160
  IO.println s!"restored at 216, by the genesis: {describe now}"
  IO.println s!"restored at 216, taking 400 ms (as before): {describe before}"
  -- slot 224, epoch 3's first: the years since inflation started (slot 0), in slots of 200 ms
  let y := Epoch.years now 0 224
  let y0 := Epoch.years before 0 224
  IO.println s!"years to slot 224, in 200 ms slots: {Double.toU64 (Double.mul y 0x41a2cf346bef9db2)} by the genesis, {Double.toU64 (Double.mul y0 0x41a2cf346bef9db2)} as before"
  -- mainnet: restored after the 350 ms feature took effect, with no genesis given: 400 ms before, as ever
  let mainnetOn : Array (Option UInt64) := #[some (1019 * 432000), some (1023 * 432000), some (1036 * 432000), some (1052 * 432000)]
  IO.println s!"mainnet, restored at epoch 1,060: {describe (SlotTime.restored SlotTime.legacy 200000000 0x41a2cf346bef9db2 (1060 * 432000) mainnetOn 432000 0 0)}"
