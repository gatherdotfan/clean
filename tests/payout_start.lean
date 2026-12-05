import Solana.Resume

/-! A run that starts from a snapshot taken while an epoch's stake rewards are being paid (the EpochRewards
sysvar active) stops (`Resume.payoutAtStart`): Agave works out again what is still owed when it loads one
(`recalculate_partitioned_rewards_if_active`), and this client cannot, so going on would pay none of it and
leave the sysvar active. A snapshot taken before an epoch's first block or after its payout, or one with no
EpochRewards sysvar, goes on. -/

/-- The EpochRewards sysvar's data: payout from block height `from_` over `blocks` blocks, and `active`. -/
def record (from_ blocks : UInt64) (active : UInt8) : ByteArray := Id.run do
  let mut b := Wire.putU64 (Wire.putU64 ByteArray.empty from_) blocks
  for _ in [0:64] do
    b := b.push 9
  return b.push active

def say (what : String) (data : ByteArray) : IO Unit :=
  let wrong := Resume.payoutAtStart data
  IO.println s!"{what}: {if wrong != "" then s!"STOPS: the snapshot {wrong}" else "goes on"}"

def main : IO Unit := do
  say "a snapshot taken during the payout" (record 455286731 293 1)
  say "a snapshot taken after the payout" (record 455286731 293 0)
  say "a snapshot with no EpochRewards sysvar" ByteArray.empty
  say "a snapshot whose EpochRewards sysvar is cut short" ((record 455286731 293 1).extract 0 80)
