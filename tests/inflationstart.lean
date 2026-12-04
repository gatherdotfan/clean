import Solana.Epoch
import Solana.Features
import Encoding.Hex

/-! When inflation's years start (`Features.inflationStart`, `Epoch.inflationFrom`), against Agave's
`get_inflation_start_slot` and `inflation_start_slot_aligned_to_rewards` (`runtime/src/bank.rs`, 4.3.2).

- **Mainnet**: full inflation's two features turned on in epoch 150, pico inflation before them (the slots
  below are slots of those epochs; which ones does not change the result): the years count from the first
  slot of epoch 149, slot 64,368,000, the slot the client hard-coded, and the budget of epoch 1099 is the
  one `tests/epoch.lean` checks against the chain.
- **The order of the rules**: the earliest full inflation on wins; mainnet's counts only once both its
  features are on; without full inflation, pico inflation's slot; without either, slot 0. Turned on in
  epoch 0, the epoch before is epoch 0 too.
- **A cluster whose genesis turns them on at slot 0** (the local cluster): the years count from slot 0.
  Counting from 64,368,000, past every slot of such a cluster's first years, gave no sensible number of
  years, and so a budget unlike Agave's at the first epoch's end.
- **Warm-up epochs**: aligned to the warm-up epoch before. -/

def mainnetInflation : ByteArray :=
  Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 ByteArray.empty 0x3FB47AE147AE147B) 0x3F8EB851EB851EB8) 0x3FC3333333333333) 0) 0

def hex (x : UInt64) : String := Hex.encode (Wire.putU64 ByteArray.empty x)

def main : IO Unit := do
  -- mainnet: devnet's full inflation off; the vote and the switch in epoch 150; pico inflation earlier
  let mainnet : Array (Option UInt64) := #[none, some 64800000, some 64800004, some 31104000]
  let start := Features.inflationStart mainnet
  let from_ := Epoch.inflationFrom start 432000 0 0
  IO.println s!"mainnet: turned on at slot {start}, years from slot {from_} (the old constant: {from_ == 64368000})"
  let budget := Epoch.budget SlotTime.mainnet from_ mainnetInflation EpochSchedule.mainnet 1099 638347057048434772
  IO.println s!"mainnet: budget of epoch 1099 {budget} (as before: {budget == Epoch.budget SlotTime.mainnet 64368000 mainnetInflation EpochSchedule.mainnet 1099 638347057048434772})"

  -- the order of the rules
  IO.println s!"the switch without the vote: {Features.inflationStart #[none, none, some 64800004, some 31104000]} (pico's)"
  IO.println s!"devnet's before mainnet's: {Features.inflationStart #[some 432000, some 64800000, some 64800004, some 31104000]}; after: {Features.inflationStart #[some 99999999, some 64800000, some 64800004, none]}"
  IO.println s!"only pico: {Features.inflationStart #[none, none, none, some 31104000]}; none on: {Features.inflationStart #[none, none, none, none]}"
  IO.println s!"turned on in epoch 0: years from {Epoch.inflationFrom 5 432000 0 0}; in epoch 1: {Epoch.inflationFrom 432000 432000 0 0}; in epoch 3: {Epoch.inflationFrom 1296001 432000 0 0}"

  -- a cluster whose genesis turns everything on at slot 0, with 200 ms slots and full inflation
  let local_ : Array (Option UInt64) := #[some 0, some 0, some 0, some 0]
  let rs : Array SlotTime.Regime := #[⟨0, 200000000, 0x41a2cf346bef9db2⟩]
  let localFrom := Epoch.inflationFrom (Features.inflationStart local_) 432000 0 0
  IO.println s!"slot 0 cluster: years from slot {localFrom}; to the end of epoch 0: {hex (Epoch.years rs localFrom 432000)} (from 64,368,000 instead: {hex (Epoch.years rs 64368000 432000)})"
  IO.println s!"slot 0 cluster: budget of epoch 1 on 500M SOL {Epoch.budget rs localFrom mainnetInflation EpochSchedule.mainnet 1 500000000000000000} (from 64,368,000 instead: {Epoch.budget rs 64368000 mainnetInflation EpochSchedule.mainnet 1 500000000000000000})"

  -- warm-up epochs: Agave's EpochSchedule::custom(8192, 8192, true), first normal epoch 8 from slot 8160
  IO.println s!"warm-up: turned on at slot 100 (epoch 2): years from {Epoch.inflationFrom 100 8192 8 8160}; at slot 9000 (epoch 8): {Epoch.inflationFrom 9000 8192 8 8160}; at slot 20000 (epoch 9): {Epoch.inflationFrom 20000 8192 8 8160}"
