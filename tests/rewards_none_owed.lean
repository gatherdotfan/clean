import RunReplay

/-! The stake rewards of an epoch, paid over the blocks after its first (`RunReplay.turn`, `RunReplay.payShare`).

An epoch whose turn finds no stake reward to pay still records a payout of one block in the EpochRewards
sysvar, active, as Agave does (`get_reward_distribution_num_blocks` clamps to at least one). The block after
the first must then pay that empty share and set the sysvar inactive (Agave's
`distribute_partitioned_epoch_rewards`, when `height + 1 >= distribution_end_exclusive`): if it does not, the
sysvar stays active and every later bank hash differs from Agave's. A payout of two blocks pays one share
each, and only the second ends it. -/

open RunReplay

def world0 : World := ⟨Array.emptyWithCapacity 0, Array.emptyWithCapacity 0, Held.empty 1024, Array.emptyWithCapacity 0,
  Held.empty 1024, ByteArray.empty, AccountCache.off, Held.empty 1⟩

def u64s (xs : Array UInt64) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (8 * xs.size)
  for x in xs do
    b := Wire.putU64 b x
  return b

def fill (k : UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 32
  for _ in [0:32] do
    b := b.push k
  return b

def row (k : UInt8) (reward : UInt64) : ByteArray := fill k ++ u64s #[reward, 0, 0]

def say (what : String) (w : World) (owing : ByteArray) (owingFrom : Array UInt64) : IO Unit := do
  let r := (← w.get Sbpf.epochRewardsSysvar).data
  IO.println s!"{what}: sysvar from height {Wire.u64 r 0}, {Wire.u64 r 8} block(s), {Wire.u64 r 72} paid, active {Wire.u8 r 80}; {owing.size / 56} reward(s) owed, {owingFrom.size} share bound(s)"

def main : IO Unit := do
  let machine := Sbpf.Machine.create ⟨0, 0, 0, 0, 0⟩ 200000
  let manifest := Snapshot.parse ByteArray.empty
  -- an epoch's turn with no stake account at all: no reward, one block of payout
  let (writes, _, rows, starts, _) ← turn world0 machine manifest ByteArray.empty 5 1000000 99 (fill 7) 4096 RunReplay.admissionLamports
  let mut w := world0
  for a in writes do
    w := w.keep a true
  let mut owing := rows
  let mut owingFrom := starts
  say "turn at height 99" w owing owingFrom
  for height in [100:103] do
    let (paid, _, _, o, f) ← payShare w machine owing owingFrom height.toUInt64 5
    for a in paid do
      w := w.keep a true
    owing := o
    owingFrom := f
    say s!"height {height}" w owing owingFrom
  -- a payout of two blocks, one reward each (to addresses that hold no stake account: paid to no one)
  let mut v := world0.keep ⟨Sbpf.epochRewardsSysvar, Sbpf.systemProgram, 1, (u64s #[200, 2, 0, 0, 0, 0, 0, 0, 0, 0]).push 1, false⟩ true
  owing := row 1 10 ++ row 2 20
  owingFrom := #[0, 1, 2]
  say "two blocks" v owing owingFrom
  for height in [200:203] do
    let (paid, _, _, o, f) ← payShare v machine owing owingFrom height.toUInt64 5
    for a in paid do
      v := v.keep a true
    owing := o
    owingFrom := f
    say s!"height {height}" v owing owingFrom
