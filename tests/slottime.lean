import Solana.SlotTime
import Solana.Epoch
import Solana.Alpenglow

/-! How long slots last (`Solana.SlotTime`), against Agave's `SlotParamsArchive`
(`runtime/src/slot_params.rs`).

- **Mainnet's history** follows from its four slot-time features: each was turned on in an epoch and took
  effect at the start of the next. It must give the table the client used to hard-code.
- **Spans**: the time slots take (`slot_range_duration_nanos`, both ends included), within a regime and
  across a change.
- **A cluster whose genesis makes 400 ms slots** and that never shortened them. A footer dates the vote
  rewards of the slot eight back 3.2 s before the block was produced, not 1.6 s. That date goes into the
  vote accounts, and so into the bank hash: with 200 ms hard-coded, 21 of 37 blocks of such a cluster had
  another bank hash than Agave's. The bounds on a leader's clock and its slots' deadlines stretch with it.
- **A cluster whose genesis makes 200 ms slots**, with the features on from genesis (the local cluster's).
- **Warm-up epochs**: the epoch schedule Agave uses for when a feature takes effect. -/

def describe (rs : Array SlotTime.Regime) : String := Id.run do
  let mut out := ""
  for r in rs do
    out := out ++ s!"[from {r.from_}: {r.ns / 1000000} ms, {r.perYear} a year] "
  return out

def main : IO Unit := do
  -- mainnet: turned on in epochs 1,019, 1,023, 1,036 and 1,052, some way into each
  let acts : Array (Option UInt64) := #[some (1019 * 432000 + 1234), some (1023 * 432000 + 9), some (1036 * 432000 + 400000),
    some (1052 * 432000 + 77)]
  let derived := SlotTime.regimes SlotTime.legacy acts 432000 0 0
  IO.println s!"mainnet, from its features: {describe derived}"
  IO.println s!"  the same as the table: {describe derived == describe SlotTime.mainnet}"
  -- (the manifest has 200 ms now; read with it as the baseline, the 200 ms change is in force at a later slot)
  let fromManifest := SlotTime.regimes ⟨0, 200000000, 0x41a2cf346bef9db2⟩ acts 432000 0 0
  IO.println s!"  from the manifest's 200 ms alone: {describe fromManifest}"
  IO.println s!"  a slot of 2026: {SlotTime.nsAt SlotTime.mainnet 474319150} ns; eight slots back to it: {SlotTime.span SlotTime.mainnet 474319143 474319150} ns"
  IO.println s!"  across the changes, slots 440639998 to 440640001: {SlotTime.span SlotTime.mainnet 440639998 440640001} ns (2 × 400 + 2 × 350 ms)"
  IO.println s!"  slots 440000000 to 455000000: {SlotTime.span SlotTime.mainnet 440000000 455000000} ns"
  IO.println s!"  nothing from a slot to one before it: {SlotTime.span SlotTime.mainnet 10 9}"
  IO.println s!"  years to slot 474768000: {SlotTime.years SlotTime.mainnet 64368000 474768000} (as before: {Epoch.years SlotTime.mainnet 64368000 474768000})"
  -- a 400 ms genesis, never shortened
  let slow := SlotTime.regimes ⟨0, 400000000, 0x4192cf346bef9db2⟩ #[none, none, none, none] 432000 0 0
  IO.println s!"400 ms genesis: {describe slow}"
  let produced : UInt64 := 1764000000123456789
  let slot : UInt64 := 1100
  let about := slot - 8
  let nanos := produced - SlotTime.span slow (about + 1) slot
  IO.println s!"  a footer of slot {slot} produced at {produced} dates slot {about} at {nanos} ({(produced - nanos) / 1000000} ms before)"
  let st : Alpenglow.VoteState := { Alpenglow.VoteState.parse ByteArray.empty with timestamp := 0 }
  let after := st.voted about nanos
  IO.println s!"  the vote account's timestamp: slot {after.timestampSlot}, second {after.timestamp} (with 200 ms: second {(st.voted about (produced - 200000000 * 8)).timestamp})"
  IO.println s!"  a leader's clock after a parent of slot 1095, for slot 1100: at most {2 * SlotTime.span slow 1096 1100} ns later"
  IO.println s!"  the deadlines of the window from 1100: {SlotTime.span slow 1100 1100 / 1000000}, {SlotTime.span slow 1100 1101 / 1000000}, {SlotTime.span slow 1100 1102 / 1000000}, {SlotTime.span slow 1100 1103 / 1000000} ms"
  -- a 200 ms genesis, every feature on from genesis
  let all0 : Array (Option UInt64) := #[some 0, some 0, some 0, some 0]
  let fast := SlotTime.regimes ⟨0, 200000000, 0x41a2cf346bef9db2⟩ all0 432000 0 0
  IO.println s!"200 ms genesis, the features on at slot 0: {describe fast}"
  IO.println s!"  eight slots: {SlotTime.span fast 1093 1100} ns, over the epoch's end: {SlotTime.span fast 431996 432003} ns"
  -- the 350 ms one alone, on a 400 ms genesis; and one that would lengthen slots, passed over
  IO.println s!"400 ms genesis, the 350 ms feature in epoch 3: {describe (SlotTime.regimes SlotTime.legacy #[some (3 * 432000), none, none, none] 432000 0 0)}"
  IO.println s!"300 ms genesis, the 350 ms feature on: {describe (SlotTime.regimes ⟨0, 300000000, 0x41991445e53f7cee⟩ #[some 5, none, none, none] 432000 0 0)}"
  -- (taking effect at slot 0 replaces the baseline)
  -- (epochs of one slot: a feature turned on at slot 0 takes effect at slot 1)
  IO.println s!"one-slot epochs, the 200 ms feature at slot 0: {describe (SlotTime.regimes SlotTime.legacy #[none, none, none, some 0] 1 0 0)}"
  -- warm-up: epochs of 32, 64, 128, … slots, normal from epoch 14 (slot 524,256) at 8,192 a slot
  IO.println s!"warm-up epochs of slots 0, 31, 32, 95, 96, 524255, 524256, 532448: {SlotTime.epochOf 8192 14 524256 0} {SlotTime.epochOf 8192 14 524256 31} {SlotTime.epochOf 8192 14 524256 32} {SlotTime.epochOf 8192 14 524256 95} {SlotTime.epochOf 8192 14 524256 96} {SlotTime.epochOf 8192 14 524256 524255} {SlotTime.epochOf 8192 14 524256 524256} {SlotTime.epochOf 8192 14 524256 532448}"
  IO.println s!"  their first slots, epochs 0 to 3, 14, 15: {SlotTime.firstSlot 8192 14 524256 0} {SlotTime.firstSlot 8192 14 524256 1} {SlotTime.firstSlot 8192 14 524256 2} {SlotTime.firstSlot 8192 14 524256 3} {SlotTime.firstSlot 8192 14 524256 14} {SlotTime.firstSlot 8192 14 524256 15}"
