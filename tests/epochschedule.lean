import Solana.EpochSchedule
import Solana.VoteService
import Solana.LeaderSchedule

/-! Epochs as the cluster's genesis lays them out (`Solana.EpochSchedule`), against Agave's
`EpochSchedule` (`solana-epoch-schedule` 3.4.0: `get_epoch_and_slot_index`, `get_first_slot_in_epoch`,
`get_slots_in_epoch`, `custom`).

- **Mainnet's** (432,000 slots an epoch, no warm-up) must give what the client hard-coded before:
  `slot / 432000`, `slot % 432000`, and "in the last 30,000 slots" as an index of 402,000 or more.
- **A genesis with warm-up epochs**: `EpochSchedule::custom(8192, 8192, true)`, whose first normal epoch
  is 8, from slot 8,160. Epoch `e` before it holds `32 · 2^e` slots.
- **A cluster of 8,192-slot epochs** (`solana-genesis --slots-per-epoch 8192`): the vote service counts
  a vote of slot 24,581 as one of epoch 3, from epoch 3's validators. Taking epochs of 432,000 slots, it
  looked for the validators of epoch 0, and a vote from a validator of epoch 3 only was not counted;
  near the end of an epoch it did not speak to the next epoch's validators either.
- **The leader schedule's table** names the epoch of each slot it covers (the follow tile picks the
  turbine tree of the slot's epoch by it). -/

open VoteService

def nodeOf (k : Nat) : ByteArray := Sha256.hash s!"node {k}".toUTF8

/-- An epoch's validators as the executor writes them, with 48 zero bytes for BLS keys. -/
def file (ks : Array Nat) (stakes : Array UInt64) : ByteArray := Id.run do
  let mut zeros := ByteArray.emptyWithCapacity 48
  for _ in [0:48] do
    zeros := zeros.push 0
  let mut b := ByteArray.empty
  for h : i in [0:ks.size] do
    let k := ks[i]
    b := Wire.putU64 (b ++ Sha256.hash s!"vote {k}".toUTF8 ++ nodeOf k ++ zeros) stakes[i]!
  return b

def names (ids : Array ByteArray) : String := Id.run do
  let mut s := ""
  for id in ids do
    for k in [0:6] do
      if id == nodeOf k then
        s := s ++ s!" {k}"
  return s

def whose (sch : EpochSchedule.Schedule) (epochs : Array Epoch) (node : ByteArray) (slot root : UInt64) : String :=
  match rankFor sch epochs (nodeOf 5) node slot root (root + 3) with
  | none => "not counted"
  | some (e, k) => s!"counted as rank {k} of epoch {e.signers.epoch}"

def epochName (o : Option UInt64) : String :=
  match o with
  | some e => toString e
  | none => "none"

def readBack (b : ByteArray) (s : EpochSchedule.Schedule) : String :=
  match EpochSchedule.ofBytes b with
  | some r => if EpochSchedule.same r s then "the same" else "another"
  | none => "nothing"

def main : IO Unit := do
  -- mainnet: as hard-coded before
  let m := EpochSchedule.mainnet
  let slots : Array UInt64 := #[0, 1, 401999, 402000, 431999, 432000, 475200000, 475200100, 475601999, 475602000, 475631999, 475632000]
  let mut same := true
  for s in slots do
    let wasLast := s % 432000 >= 432000 - 30000
    if m.epochOf s != s / 432000 || m.into s != s % 432000 || m.inLast 30000 s != wasLast || m.firstSlot (m.epochOf s) != s / 432000 * 432000 || m.length (m.epochOf s) != 432000 then
      same := false
      IO.println s!"mainnet: slot {s} differs"
  IO.println s!"mainnet: epoch, index, first slot, length and the last 30,000 as before for {slots.size} slots: {same}"
  IO.println s!"mainnet: slot 475200100 is in epoch {m.epochOf 475200100}, {m.into 475200100} in"

  -- warm-up: Agave's EpochSchedule::custom(8192, 8192, true)
  let w : EpochSchedule.Schedule := ⟨8192, 8, 8160⟩
  let mut line := ""
  for s in (#[0, 31, 32, 95, 96, 223, 224, 4063, 4064, 8159, 8160, 16351, 16352, 24544] : Array UInt64) do
    line := line ++ s!" {s}:{w.epochOf s}+{w.into s}"
  IO.println s!"warm-up, slot:epoch+index:{line}"
  line := ""
  for e in [0:11] do
    line := line ++ s!" {e}:{w.firstSlot e.toUInt64}/{w.length e.toUInt64}"
  IO.println s!"warm-up, epoch:first slot/length:{line}"
  -- every slot of the first 40,000 is in the epoch whose range holds it
  let mut held := true
  for k in [0:40000] do
    let s := k.toUInt64
    let e := w.epochOf s
    if s < w.firstSlot e || s >= w.firstSlot e + w.length e then
      held := false
  IO.println s!"warm-up: each of slots 0 to 39,999 in its epoch's range: {held}"

  -- the schedule as the executor leaves it for the vote service
  let short : EpochSchedule.Schedule := ⟨8192, 0, 0⟩
  IO.println s!"written and read back: {readBack (EpochSchedule.toBytes short) short}; 23 bytes of it: {readBack ((EpochSchedule.toBytes short).extract 0 23) short}; of no slots an epoch: {readBack (EpochSchedule.toBytes ⟨0, 0, 0⟩) ⟨0, 0, 0⟩}"

  -- a cluster of 8,192-slot epochs: epoch 2's validators are 0 1 2, epoch 3's are 2 3 4
  let e2 := Epoch.read 2 (file #[0, 1, 2] #[50, 40, 30])
  let e3 := Epoch.read 3 (file #[2, 3, 4] #[60, 50, 10])
  let es := #[e2, e3]
  let start : UInt64 := 3 * 8192
  IO.println s!"8192-slot epochs: a vote of slot {start + 5} from validator 4 (of epoch 3 only): {whose short es (nodeOf 4) (start + 5) (start + 2)}; taking 432,000-slot epochs: {whose m es (nodeOf 4) (start + 5) (start + 2)}"
  IO.println s!"8192-slot epochs: a vote of slot {start - 5} from validator 0 (of epoch 2 only): {whose short es (nodeOf 0) (start - 5) (start - 8)}"
  IO.println s!"8192-slot epochs: peers with the root 100 before epoch 3:{names (peers short es (start - 100))}; taking 432,000-slot epochs:{names (peers m es (start - 100))}"
  IO.println s!"8192-slot epochs: peers with the root at epoch 3's 8th slot:{names (peers short es (start + 7))}; at its 9th:{names (peers short es (start + 8))}"

  -- the leader schedule's table: the epoch of the slots it covers
  let mut voters : Array Snapshot.Voter := Array.emptyWithCapacity 3
  for k in [0:3] do
    voters := voters.push ⟨Sha256.hash s!"vote {k}".toUTF8, nodeOf k, (k + 1).toUInt64 * 100, ByteArray.empty, ByteArray.empty, 0⟩
  let table := LeaderSchedule.entry ⟨2, 600, voters⟩ (short.firstSlot 2) 8192 0 ++ LeaderSchedule.entry ⟨3, 600, voters⟩ (short.firstSlot 3) 8192 0
  line := ""
  for s in (#[16383, 16384, 24575, 24576, 32767, 32768] : Array UInt64) do
    line := line ++ s!" {s}:{epochName (LeaderSchedule.epochAt table s)}"
  IO.println s!"the table's epochs, slot:epoch:{line}"
