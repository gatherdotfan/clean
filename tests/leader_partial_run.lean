import Solana.LeaderSchedule
import Crypto.Sha256

/-! The leader of a slot in an epoch whose length is not a multiple of four.

Agave draws one leader for each whole run of four slots of the epoch (`len / repeat` of them, rounded down,
`leader-schedule/src/lib.rs`), and finds a slot's leader as `slot_leaders[slot_index % num_slots / repeat]`,
where `num_slots` is those whole runs' slots (`leader-schedule/src/vote_keyed.rs`, v4.3.2). So the slots of a
last run cut short wrap round to the epoch's first leader. Mainnet's and cluster.sh's epochs are multiples of
four long; a genesis with, say, 33 slots an epoch is not. -/

def nodeOf (k : Nat) : ByteArray := Sha256.hash s!"node {k}".toUTF8

def voters : Array Snapshot.Voter := Id.run do
  let mut vs : Array Snapshot.Voter := Array.emptyWithCapacity 5
  for k in [0:5] do
    vs := vs.push ⟨Sha256.hash s!"vote {k}".toUTF8, nodeOf k, (k + 1).toUInt64 * 1000 + k.toUInt64, ByteArray.empty, ByteArray.empty, 0⟩
  return vs

/-- Which of the five a node is (`-` if none). -/
def name (node : ByteArray) : String := Id.run do
  for k in [0:5] do
    if nodeOf k == node then
      return s!"{k}"
  return "-"

/-- The leader of the `i`th slot of an epoch of `slots` slots, as Agave's `Index` gives it. -/
def agave (epoch : UInt64) (slots i : Nat) : ByteArray := Id.run do
  let sorted := LeaderSchedule.sorted voters
  let picks := LeaderSchedule.draw voters epoch slots LeaderSchedule.run
  let numSlots := picks.size * LeaderSchedule.run
  if numSlots == 0 then
    return ByteArray.empty
  return sorted[picks[i % numSlots / LeaderSchedule.run]!]!.node

/-- How many of the slots of `epoch` (of `slots` slots, from `first`) the table gives Agave's leader, and the
leaders of its last `tail` slots. -/
def check (t : ByteArray) (epoch first : UInt64) (slots tail : Nat) : Nat × String := Id.run do
  let mut same := 0
  let mut names := ""
  for i in [0:slots] do
    let got := LeaderSchedule.leaderAt t (first + i.toUInt64)
    if got == agave epoch slots i then
      same := same + 1
    if i + tail >= slots then
      names := names ++ s!" {name got}"
  return (same, names)

def main : IO Unit := do
  -- 33-slot epochs: eight whole runs of four, then one slot
  let e7 := LeaderSchedule.entry ⟨7, 600, voters⟩ (7 * 33) 33 0
  let e8 := LeaderSchedule.entry ⟨8, 600, voters⟩ (8 * 33) 33 0
  let both := e7 ++ e8
  let (same7, tail7) := check both 7 (7 * 33) 33 6
  let (same8, tail8) := check both 8 (8 * 33) 33 6
  IO.println s!"33-slot epochs: epoch 7, {same7} of 33 slots as Agave; its last six slots led by{tail7}, its first by {name (LeaderSchedule.leaderAt both (7 * 33))}"
  IO.println s!"33-slot epochs: epoch 8, {same8} of 33 slots as Agave; its last six slots led by{tail8}, its first by {name (LeaderSchedule.leaderAt both (8 * 33))}"
  -- the last epoch of the table: its partial run is at the end of the table's bytes
  let (alone, _) := check e8 8 (8 * 33) 33 0
  IO.println s!"33-slot epoch 8 alone in its table: {alone} of 33 slots as Agave; slot {8 * 33 + 33} has a leader: {(LeaderSchedule.leaderAt e8 (8 * 33 + 33)).size != 0}"
  -- 35-slot epochs: three slots past the last whole run, each the first leader's
  let e9 := LeaderSchedule.entry ⟨9, 600, voters⟩ 1000 35 0
  let (same9, tail9) := check e9 9 1000 35 5
  IO.println s!"35-slot epoch 9: {same9} of 35 slots as Agave; its last five slots led by{tail9}, its first by {name (LeaderSchedule.leaderAt e9 1000)}"
  -- a multiple of four long: unchanged
  let e10 := LeaderSchedule.entry ⟨10, 600, voters⟩ 2000 32 0
  let (same10, _) := check e10 10 2000 32 0
  IO.println s!"32-slot epoch 10: {same10} of 32 slots as Agave"
  -- fewer than four slots: no whole run, so no leader (Agave's index would divide by zero)
  let e11 := LeaderSchedule.entry ⟨11, 600, voters⟩ 3000 3 0
  IO.println s!"3-slot epoch 11: table bytes {e11.size}, slot 3000 has a leader: {(LeaderSchedule.leaderAt e11 3000).size != 0}"
