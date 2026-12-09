import Solana.Resume

/-! What `leansol replay --live` (or `--resume`) does with the state it finds saved (`Resume`): only a file
that is not there (ENOENT) may mean anything, and only where a run leaves none; anything else stops the run
before the log of changes is touched. -/

def bytes (n : Nat) (fill : UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for _ in [0:n] do
    b := b.push fill
  return b

/-- A bank.bin as a checkpoint writes it, with `recent` blockhashes. -/
def bank (tag : ByteArray) (fields recent : Nat) : ByteArray := tag ++ bytes (fields - 8) 7 ++ bytes (32 * recent) 9

/-- Whether a run goes on from a bank.bin of the version before under a fee rate governor (`Resume.legacyFee`). -/
def feeSay (what : String) (r : String × UInt64) : IO Unit :=
  IO.println s!"bank.bin of the version before, {what}: {if r.1 != "" then s!"STOPS: {r.1}" else s!"goes on from it at {r.2} lamports a signature"}"

def say (what : String) (r : String × Bool) : IO Unit :=
  IO.println s!"{what}: {if r.1 != "" then s!"STOPS: {r.1}" else if r.2 then "goes on from bank.bin" else "starts from the snapshot"}"

/-- An epoch's stakes as its turn writes them: `voters` validators (each of stake 0x0303030303030303, the bytes
being 3), and their total. -/
def stakes (epoch : UInt64) (voters : Nat) : ByteArray :=
  Wire.putU64 (Wire.putU64 ByteArray.empty epoch) (voters.toUInt64 * 0x0303030303030303) ++ bytes (160 * voters) 3

/-- The EpochRewards sysvar's data during a payout from block height `from_` over `blocks` blocks, from the
parent blockhash all `seed`. -/
def payout (from_ blocks : UInt64) (seed : UInt8) : ByteArray :=
  (Wire.putU64 (Wire.putU64 ByteArray.empty from_) blocks ++ bytes 32 seed ++ bytes 32 0).push 1

/-- The head of a rewards.bin of the payout from block height 1000 over `blocks` blocks, from the parent
blockhash all 4s, as the turn writes it. -/
def head (blocks : UInt64) : ByteArray := Resume.rewardsTag ++ (payout 1000 blocks 4).extract 0 48

/-- A rewards.bin saying it has `count` shares, with `shares` starts written, then `rows` rewards and `extra` bytes. -/
def rewards (count : UInt64) (shares rows extra : Nat) : ByteArray := Id.run do
  let mut b := Wire.putU64 (head (count - 1)) count
  for k in [0:shares] do
    b := Wire.putU64 b k.toUInt64
  return b ++ bytes (56 * rows + extra) 5

/-- A rewards.bin with the share boundaries `starts` (each block pays the rewards from its start to the next's),
then `rows` rewards, as the turn writes it (`Resume.rewardsFile`). -/
def rewardsWith (starts : Array UInt64) (rows : Nat) : ByteArray :=
  Resume.rewardsFile (payout 1000 (starts.size.toUInt64 - 1) 4) starts (bytes (56 * rows) 5)

def keysSay (what : String) (why : UInt64) (file : ByteArray) : IO Unit := do
  let (wrong, keys) := Resume.stakeKeysOf why file 128
  IO.println s!"stake-keys.bin {what}: {if wrong != "" then s!"STOPS: {wrong}" else s!"{keys.size / 32} addresses"}"

def stakesSay (what : String) (why : UInt64) (file : ByteArray) : IO Unit := do
  let (wrong, there) := Resume.stakesOf 12 why file 1000
  IO.println s!"stakes-12.bin {what}: {if wrong != "" then s!"STOPS: {wrong}" else if there then "taken" else "none further"}"

/-- What a run going on from a state saved during a payout does with `file`: the payout it was written for, as the
EpochRewards sysvar of the state says (`payout`), unless `record` is given. -/
def rewardsAgainst (what : String) (why : UInt64) (file record : ByteArray) : IO Unit := do
  let wrong := Resume.rewardsOf why file 4096 record
  if wrong != "" then
    IO.println s!"rewards.bin {what}: STOPS: {wrong}"
  else
    let (bounds, rows) := Resume.rewardsParts file
    IO.println s!"rewards.bin {what}: taken, {bounds.size} share bounds, {rows.size / 56} rewards"

def rewardsSay (what : String) (why : UInt64) (file : ByteArray) : IO Unit :=
  rewardsAgainst what why file (if file.size >= 56 then (file.extract 8 56 ++ bytes 32 0).push 1 else payout 1000 3 4)

def processedSay (what : String) (why : UInt64) (file : ByteArray) : IO Unit := do
  let (wrong, kept) := Resume.processedOf 1096 why file 4096
  let mut words := 0
  for b in kept do
    words := words + b.size
  IO.println s!"processed-1096.bin {what}: {if wrong != "" then s!"STOPS: {wrong}" else s!"{kept.size} blocks, {words} words"}"

def cacheSay (what : String) (why : UInt64) (file : ByteArray) : IO Unit := do
  let (wrong, cache) := Resume.statusCacheOf why file 4096
  let (keys, hashes) := StatusCache.size cache
  IO.println s!"status_cache.bin {what}: {if wrong != "" then s!"STOPS: {wrong}" else s!"{keys} keys under {hashes} blockhashes"}"

/-- A status_cache.bin as Agave writes it: one root slot, one blockhash at place 0, `keys` transactions that went
through. -/
def statusCache (keys : Nat) : ByteArray := Id.run do
  let mut b := Wire.putU64 ByteArray.empty 1
  b := (Wire.putU64 b 10).push 1
  b := Wire.putU64 b 1
  b := b ++ bytes 32 4
  b := Wire.putU64 (Wire.putU64 b 0) keys.toUInt64
  for k in [0:keys] do
    b := Wire.putU32 (b ++ bytes 20 k.toUInt8) 0
  return b

def main : IO Unit := do
  let good := bank Resume.bankMagic 2168 151
  -- bank.bin
  say "neither --live nor --resume" (Resume.bankStart false false 21 ByteArray.empty 0 0)
  say "--live, no bank.bin, no log" (Resume.bankStart true false 2 ByteArray.empty 2 0)
  say "--live, no bank.bin, an empty log" (Resume.bankStart true false 2 ByteArray.empty 0 0)
  say "--live, no bank.bin, a log with bytes" (Resume.bankStart true false 2 ByteArray.empty 0 13181)
  say "--live, no bank.bin, a log that cannot be looked at" (Resume.bankStart true false 2 ByteArray.empty 13 0)
  say "--resume, no bank.bin" (Resume.bankStart false true 2 ByteArray.empty 0 13181)
  say "--live, bank.bin as saved" (Resume.bankStart true false 0 good 0 13181)
  say "--resume, bank.bin as saved" (Resume.bankStart false true 0 good 0 13181)
  say "--live, bank.bin with no recent blockhashes" (Resume.bankStart true false 0 (bank Resume.bankMagic 2168 0) 0 13181)
  say "--live, bank.bin of the version before" (Resume.bankStart true false 0 (bank Resume.bankMagicOld 2152 151) 0 13181)
  say "--live, bank.bin a directory (EISDIR)" (Resume.bankStart true false 21 ByteArray.empty 0 13181)
  say "--live, bank.bin not readable (EACCES)" (Resume.bankStart true false 13 ByteArray.empty 0 13181)
  say "--live, bank.bin an I/O error (EIO)" (Resume.bankStart true false 5 ByteArray.empty 0 13181)
  say "--live, bank.bin empty" (Resume.bankStart true false 0 ByteArray.empty 0 13181)
  say "--live, bank.bin cut short" (Resume.bankStart true false 0 (good.extract 0 2000) 0 13181)
  say "--live, bank.bin cut inside a blockhash" (Resume.bankStart true false 0 (good.extract 0 (good.size - 5)) 0 13181)
  say "--live, bank.bin of the version before, cut short" (Resume.bankStart true false 0 (bank Resume.bankMagicOld 2152 0 |>.extract 0 2151) 0 13181)
  say "--live, bank.bin with another tag" (Resume.bankStart true false 0 (bank "LSBANK03".toUTF8 2168 151) 0 13181)
  say "--live, bank.bin of zeros" (Resume.bankStart true false 0 (bytes 7000 0) 0 13181)
  say "--live, bank.bin longer than any" (Resume.bankStart true false 0 (bank Resume.bankMagic 2168 600) 0 13181)
  -- stake-keys.bin
  keysSay "as saved" 0 (bytes 96 1)
  keysSay "empty, as saved with none met" 0 ByteArray.empty
  keysSay "missing" 2 ByteArray.empty
  keysSay "a directory" 21 ByteArray.empty
  keysSay "not whole addresses" 0 (bytes 95 1)
  keysSay "longer than it may be" 0 (bytes 160 1)
  -- stakes-N.bin
  stakesSay "as an epoch's turn writes it" 0 (stakes 12 3)
  stakesSay "with no validators" 0 (stakes 12 0)
  stakesSay "missing: the epoch has not turned" 2 ByteArray.empty
  stakesSay "a directory" 21 ByteArray.empty
  stakesSay "cut inside a validator" 0 ((stakes 12 3).extract 0 400)
  stakesSay "cut where a validator ends" 0 ((stakes 12 3).extract 0 (16 + 160 * 2))
  stakesSay "with a total not its validators'" 0 (Wire.putU64 (Wire.putU64 ByteArray.empty 12) 1000 ++ (stakes 12 3).extract 16 (16 + 160 * 3))
  stakesSay "shorter than its header" 0 (bytes 9 0)
  stakesSay "of another epoch" 0 (stakes 11 3)
  stakesSay "longer than it may be" 0 (stakes 12 7)
  -- rewards.bin
  rewardsSay "as the turn writes it" 0 (rewardsWith #[0, 10, 20, 30] 30)
  rewardsSay "as the turn writes it, with no reward (one block pays none)" 0 (rewardsWith #[0, 0] 0)
  rewardsSay "as the turn writes it, with blocks that pay none" 0 (rewardsWith #[0, 0, 2, 2, 3] 3)
  rewardsSay "missing" 2 ByteArray.empty
  rewardsSay "not readable" 13 ByteArray.empty
  rewardsSay "empty" 0 ByteArray.empty
  rewardsSay "cut inside the shares" 0 ((rewards 4 4 30 0).extract 0 76)
  rewardsSay "cut inside a reward" 0 (rewards 4 4 30 17)
  rewardsSay "a count of shares past its end" 0 (rewards 0xFF00000000000004 4 0 0)
  rewardsSay "longer than it may be" 0 (rewards 4 4 100 0)
  rewardsSay "whose blocks pay none of its reward" 0 (rewardsWith #[0, 0, 0] 1)
  rewardsSay "whose blocks pay all but its last reward" 0 (rewardsWith #[0, 1, 2] 3)
  rewardsSay "whose blocks pay past its rewards" 0 (rewardsWith #[0, 2, 4] 3)
  rewardsSay "whose first block starts past its first reward" 0 (rewardsWith #[1, 2, 3] 3)
  rewardsSay "whose blocks go back" 0 (rewardsWith #[0, 2, 1, 3] 3)
  rewardsSay "with no block" 0 (rewardsWith #[0] 0)
  rewardsSay "with no share at all" 0 (rewardsWith #[] 0)
  -- (the payout the saved state is in: rewards.bin must be the one its turn wrote)
  rewardsAgainst "of the payout the state is in" 0 (rewardsWith #[0, 10, 20, 30] 30) (payout 1000 3 4)
  rewardsAgainst "of the next epoch's payout" 0 (rewardsWith #[0, 10, 20, 30] 30) (payout 432000 3 6)
  rewardsAgainst "of a payout over other blocks" 0 (rewardsWith #[0, 10, 20, 30] 30) (payout 1000 2 4)
  rewardsAgainst "of a payout from another parent blockhash" 0 (rewardsWith #[0, 10, 20, 30] 30) (payout 1000 3 6)
  rewardsAgainst "with fewer share bounds than the payout's blocks" 0
    (Resume.rewardsFile (payout 1000 4 4) #[0, 10, 20, 30] (bytes (56 * 30) 5)) (payout 1000 4 4)
  rewardsAgainst "as an older build wrote it, with no head" 0 ((rewardsWith #[0, 10, 20, 30] 30).extract 56 (56 + 8 + 32 + 56 * 30)) (payout 1000 3 4)
  -- the status cache saved with the state (`processed-{slot}.bin`): it must be there beside a bank.bin
  let own := StatusCache.save #[#[1, 2], #[], #[3, 4, 5, 6]]
  processedSay "as a checkpoint writes it" 0 own
  processedSay "missing" 2 ByteArray.empty
  processedSay "a directory" 21 ByteArray.empty
  processedSay "no permission" 13 ByteArray.empty
  processedSay "cut short" 0 (own.extract 0 (own.size - 8))
  processedSay "longer than it may be" 0 (bytes 4097 0)
  processedSay "with a byte after it" 0 (own.push 0)
  processedSay "empty" 0 ByteArray.empty
  -- the snapshot's (`status_cache.bin`), for a run from the snapshot
  cacheSay "as Agave writes it" 0 (statusCache 3)
  cacheSay "of no slots" 0 (Wire.putU64 ByteArray.empty 0)
  cacheSay "missing" 2 ByteArray.empty
  cacheSay "a directory" 21 ByteArray.empty
  cacheSay "an I/O error" 5 ByteArray.empty
  cacheSay "longer than it may be" 0 (bytes 4097 0)
  cacheSay "cut short" 0 ((statusCache 3).extract 0 70)
  cacheSay "empty" 0 ByteArray.empty
  -- a bank.bin of the version before, by the cluster's fee rate governor: mainnet's (a target of signatures, so
  -- the next bank's lamports a signature follows from what that version does not hold), and ones without a target
  feeSay "mainnet's governor" (Resume.legacyFee FeeRate.mainnet)
  say "--live, bank.bin of the version before, mainnet's governor" (Resume.bankStartUnder FeeRate.mainnet true false 0 (bank Resume.bankMagicOld 2152 151) 0 13181)
  say "--live, bank.bin of the version before, no target of signatures" (Resume.bankStartUnder ⟨10000, 0⟩ true false 0 (bank Resume.bankMagicOld 2152 151) 0 13181)
  say "--live, bank.bin as saved, mainnet's governor" (Resume.bankStartUnder FeeRate.mainnet true false 0 good 0 13181)
  feeSay "a governor of 10,000 lamports and no target of signatures" (Resume.legacyFee ⟨10000, 0⟩)
  feeSay "a governor of 5,000 lamports and no target of signatures" (Resume.legacyFee ⟨5000, 0⟩)
