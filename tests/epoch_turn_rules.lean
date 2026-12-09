import Solana.Accounts
import RunReplay

/-! Two rules of an epoch's turn (`RunReplay.turn`), on small worlds in a store of their own.

* The stake warmup rate by the epoch of each step: the turn reads when the feature that lowered it from 25% to 9%
  was turned on (`RunReplay.warmupFrom`), the epoch of the slot its account says, or the start when there is no
  such account or it is still waiting; and a stake of 1 SOL that started warming up in epoch 3, beside 10 SOL
  effective and 10 SOL activating, has 250,000,000 lamports effective in epoch 4 if the rate fell in epoch 5,
  and 90,000,000 if it fell in epoch 4 (what the turn writes into the stake history for epoch 4).
* Where rent is free, the two accounts the turn writes for the rewards (the vote-reward budget and the stakes
  delegated in the epoch that ended) still hold a lamport, as Agave's `get_minimum_balance_for_rent_exemption`
  leaves them, and the supply counts what they hold; where rent is not free, what their size requires.
(Runs as machine code only: it uses files.) -/

open RunReplay

def base : String := "build/tests/epoch-turn-rules"

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

/-- A shard (id 0) in `dir` holding `accounts`, closed. -/
def fill (dir : String) (accounts : Array Sbpf.Account) : IO Unit := do
  Sys.mkdir dir
  let mut shard ← Accounts.Shard.create dir 0 7
  let mut pending := ByteArray.empty
  for a in accounts do
    let r := Accounts.recordFrom (a.key ++ a.owner) 0 32 a.lamports Accounts.noRent 5 a.executable a.data 0 a.data.size
    let (entry, loc) ← shard.locate pending r 0
    shard ← shard.point entry (loc == Accounts.none_) (Accounts.Shard.keyOf r 0) (shard.flushed + pending.size.toUInt64)
    pending := pending ++ r
  let _ ← shard.close pending dir 0

def worldOf (dir : String) (accounts : Array Sbpf.Account) : IO World := do
  fill dir accounts
  return ⟨#[← Accounts.Shard.openRead dir 0 7], #[], Held.empty 64, #[], Held.empty 64, ByteArray.empty, AccountCache.off, Held.empty 1⟩

/-- A stake account's data (200 bytes), `stake` delegated to `voter` from `activation` on. -/
def stakeData (voter : ByteArray) (stake activation : UInt64) : ByteArray := Id.run do
  let mut b := Wire.putU64 (Wire.putU32 (ByteArray.emptyWithCapacity 200) 2) 2282880
  b := (b ++ key "staker") ++ key "staker"
  b := Sbpf.zeros b 48
  b := Wire.putU64 (Wire.putU64 (Wire.putU64 (b ++ voter) stake) activation) 0xFFFFFFFFFFFFFFFF
  b := Wire.putU64 (Wire.putU64 b 0x3FD0000000000000) 0
  return Sbpf.zeros b (200 - b.size)

/-- A feature account turned on at `slot` (`on`), or waiting. -/
def feature (on : Bool) (slot : UInt64) : Sbpf.Account :=
  ⟨Features.warmupKey, Features.program, 1000000, if on then Wire.putU64 (ByteArray.empty.push 1) slot else Sbpf.zeros (ByteArray.empty.push 0) 8, false⟩

/-- 32 slots an epoch, from slot 0. -/
def manifest : Snapshot.Manifest :=
  let m := Snapshot.Manifest.failed ""
  { m with slotsPerEpoch := 32, firstNormalEpoch := 0, firstNormalSlot := 0 }

def sol : UInt64 := 1000000000

/-- The effective stake the turn into epoch 5 writes into the stake history for epoch 4, with `more` accounts
beside the stake history and the stake. -/
def effectiveIn4 (dir : String) (more : Array Sbpf.Account) : IO UInt64 := do
  let history := Epoch.historyWith (Sbpf.zeros ByteArray.empty (8 + 512 * 32)) 3 (10 * sol) (10 * sol) 0
  let stake : Sbpf.Account := ⟨key "stake", Bank.stakeProgram, sol + 2282880, stakeData (key "vote") sol 3, false⟩
  let mut accounts : Array Sbpf.Account := #[⟨Sbpf.stakeHistorySysvar, Sbpf.sysvarOwner, 1, history, false⟩, stake]
  for a in more do
    accounts := accounts.push a
  let w ← worldOf dir accounts
  let machine := Sbpf.Machine.create ⟨160, 0, 5, 5, 0⟩ 200000
  let (writes, _, _, _, _) ← turn w machine manifest stake.key 5 (1000 * sol) 159 (key "blockhash") 4096 1600000000
  for a in writes do
    if a.key == Sbpf.stakeHistorySysvar && Wire.u64 a.data 8 == 4 then
      return Wire.u64 a.data 16
  return 0xFFFFFFFFFFFFFFFF

/-- The turn into epoch 2 of a world with no stake, at `perByte` lamports a byte of rent: what it leaves in the
vote-reward budget and the record of delegated stakes (each held a lamport before), and how the supply moved. -/
def rewardAccounts (dir : String) (perByte : UInt64) : IO String := do
  let rent := (Wire.putU64 (Wire.putU64 ByteArray.empty perByte) 0x3FF0000000000000).push 50
  let created := Sbpf.Machine.create ⟨64, 0, 2, 3, 0⟩ 200000
  let machine := { created with sysvars := { created.sysvars with rent := rent } }
  let history : Sbpf.Account := ⟨Sbpf.stakeHistorySysvar, Sbpf.sysvarOwner, 1, Sbpf.zeros ByteArray.empty (8 + 512 * 32), false⟩
  let state := (Wire.putU64 (Wire.putU64 (Wire.putU64 ByteArray.empty 0) 32) 1).push 0
  let budget : Sbpf.Account := ⟨voteRewardAccount, Sbpf.systemProgram, 1, state, false⟩
  let listing : Sbpf.Account := ⟨delegatedStakesAccount, Sbpf.systemProgram, 1, Wire.putU64 (Wire.putU64 ByteArray.empty 0) 0, false⟩
  let w ← worldOf dir #[history, budget, listing]
  let supply := 1000 * sol
  let (writes, after, _, _, _) ← turn w machine manifest ByteArray.empty 2 supply 32 (key "blockhash") 4096 1600000000
  let mut budgetLamports : UInt64 := 0
  let mut listingLamports : UInt64 := 0
  let mut budgetSize : Nat := 0
  for a in writes do
    if a.key == voteRewardAccount then
      budgetLamports := a.lamports
      budgetSize := a.data.size
    if a.key == delegatedStakesAccount then
      listingLamports := a.lamports
  let moved := if after >= supply then s!"+{after - supply}" else s!"-{supply - after}"
  return s!"budget {budgetLamports} (its size requires {machine.rentMinimum budgetSize}), delegated stakes {listingLamports} (its size requires {machine.rentMinimum 80016}), supply {moved} (the two held 2 lamports before)"

def main : IO Unit := do
  Sys.mkdir "build"
  Sys.mkdir "build/tests"
  Sys.mkdir base
  let noFeature ← worldOf s!"{base}/no-feature" #[]
  let waiting ← worldOf s!"{base}/waiting" #[feature false 0]
  let at161 ← worldOf s!"{base}/at-161" #[feature true 161]
  IO.println s!"9% from epoch: no feature account {← warmupFrom noFeature manifest}, waiting {← warmupFrom waiting manifest}, turned on at slot 161 {← warmupFrom at161 manifest}"
  IO.println s!"1 SOL warming up from epoch 3, effective in epoch 4: the rate 9% from epoch 5 {← effectiveIn4 s!"{base}/from-5" #[feature true 160]}, from epoch 4 {← effectiveIn4 s!"{base}/from-4" #[feature true 128]}, no feature account {← effectiveIn4 s!"{base}/from-start" #[]}"
  IO.println s!"rent free: {← rewardAccounts s!"{base}/free" 0}"
  IO.println s!"rent 3,480 a byte: {← rewardAccounts s!"{base}/rent" 3480}"
