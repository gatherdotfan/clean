import Solana.Wire
import Solana.StatusCache
import Solana.FeeRate

/-!
# Going on from a saved state

What `leansol replay --live` (or `--resume`) finds in `STATE/live` when it starts, judged before anything there
is written. A run with `--live` saves its state now and then (`RunReplay.checkpoint`): the accounts changed to the
log of changes (`accounts-00.bin`), then `stake-keys.bin`, then `bank.bin`, which is what makes the log's new end
count. An epoch's turn leaves `stakes-N.bin` and `rewards.bin` beside them.

Each of these is read failing closed. Only a file that is not there (ENOENT, 2) may mean anything, and only where
its absence is what a run leaves: no `bank.bin` is a first start, and no `stakes-N.bin` is an epoch not yet
turned. Any other error, a file of the wrong size or tag, or one whose content does not fit stops the run, with
what is wrong. Taking such a file for no file would start the run from the snapshot and empty the log of
changes of a run that went on long after it.
-/

namespace Resume

/-- The tag of `bank.bin` as `checkpoint` writes it; and of the one before, without the lamports a signature
and the signatures. -/
def bankMagic : ByteArray := "LSBANK02".toUTF8
def bankMagicOld : ByteArray := "LSBANK01".toUTF8

/-- The longest `bank.bin` read back (the longest written is 2,168 + 151 × 32 = 7,000 bytes). -/
def bankMost : Nat := 16384

/-- Whether `file` is a `bank.bin` as a checkpoint writes it: the tag, the fields (2,168 bytes; 2,152 with the
older tag), and the recent blockhashes, 32 bytes each. -/
def bankWhole (file : ByteArray) : Bool :=
  if file.size >= 8 && file.extract 0 8 == bankMagic then file.size >= 2168 && (file.size - 2168) % 32 == 0
  else if file.size >= 8 && file.extract 0 8 == bankMagicOld then file.size >= 2152 && (file.size - 2152) % 32 == 0
  else false

/-- What a run going on from a `bank.bin` of the older tag (`bankMagicOld`), which holds neither its bank's lamports
a signature nor the signatures that bank processed, takes for the first, by the cluster's fee rate governor `g`
(`FeeRate`); it takes no signatures. With no target of signatures every bank's number is the governor's target,
whatever its parent's and its parent's signatures were, so that is the saved bank's too. Otherwise the next bank's
number follows from both, and a guess could register another number with its blockhash than the chain did (and
change its bank hash): what is wrong (`""` if nothing), and the number. -/
def legacyFee (g : FeeRate.Governor) : String × UInt64 :=
  if g.targetSignatures == 0 then ("", g.targetLamports)
  else (s!"bank.bin is of the older form (LSBANK01), which holds neither its bank's lamports a signature nor the signatures it processed, and under this cluster's fee rate governor ({g.targetLamports} lamports at {g.targetSignatures} signatures a slot) the next bank's lamports a signature follows from them (load a snapshot instead)", 0)

/-- What a start does with the state saved in `STATE/live`. `live`: the run goes on from it, and writes there
(`--live`); `resume`: it only reads it (`--resume`). `why` and `file`: `bank.bin` as `Sys.readFileOrWhy` read it
(asked for one byte more than `bankMost`; `why` 0 if it was read). `logWhy` and `logSize`: the log of changes
there, as `Sys.sizeOrWhy` found it (`logWhy` 2 if there is none). Returns what is wrong ("" if nothing) and
whether the run goes on from `bank.bin`.

* A run with neither goes on from the snapshot, and does not look.
* No `bank.bin`: with `--resume`, nothing to go on from, an error. With `--live`, a first start, from the
  snapshot, with a new log; but only if there is no log there, or an empty one. A log with bytes in it and no
  `bank.bin` beside it is not what a run leaves on its own unless it stopped before its first save (the log is
  written before `bank.bin`, and nothing in it counts without one), and is also what a `bank.bin` lost or moved
  away leaves: the run stops rather than empty it. Moving the log away too starts afresh.
* A `bank.bin` that cannot be read, or is not one as a checkpoint writes it: an error, never a first start. -/
def bankStart (live resume : Bool) (why : UInt64) (file : ByteArray) (logWhy logSize : UInt64) : String × Bool :=
  if !live && !resume then ("", false)
  else if why == 2 then
    if !live then ("holds no saved state: there is no bank.bin", false)
    else if logWhy != 0 && logWhy != 2 then
      (s!"has no bank.bin, and its log of changes cannot be looked at (errno {logWhy})", false)
    else if logWhy == 0 && logSize != 0 then
      (s!"has no bank.bin, but a log of changes of {logSize} bytes: not emptying it to start from the snapshot (move accounts-00.bin away too to start afresh)", false)
    else ("", false)
  else if why != 0 then (s!"bank.bin cannot be read (errno {why})", false)
  else if file.size > bankMost then (s!"bank.bin is longer than a saved state may be ({bankMost} bytes)", false)
  else if file.size < 8 || (file.extract 0 8 != bankMagic && file.extract 0 8 != bankMagicOld) then
    (s!"bank.bin is not a saved state ({file.size} bytes, without its tag)", false)
  else if !bankWhole file then (s!"bank.bin is cut short or damaged ({file.size} bytes)", false)
  else ("", true)

/-- `bankStart`, and a `bank.bin` of the older tag is gone on from only where the cluster's fee rate governor `g`
leaves no doubt what it does not hold (`legacyFee`). -/
def bankStartUnder (g : FeeRate.Governor) (live resume : Bool) (why : UInt64) (file : ByteArray) (logWhy logSize : UInt64) : String × Bool :=
  let r := bankStart live resume why file logWhy logSize
  if r.1 == "" && r.2 && file.extract 0 8 == bankMagicOld && (legacyFee g).1 != "" then ((legacyFee g).1, false) else r

/-- The stake accounts met since the snapshot, from `stake-keys.bin` as `Sys.readFileOrWhy` read it (asked for
one byte more than `most`). A checkpoint writes it before every `bank.bin`, so with a `bank.bin` there it must be
there too: no file is an error, as are a file that cannot be read, one longer than `most`, and one that is not
whole addresses (32 bytes each). Returns what is wrong ("" if nothing) and the addresses. -/
def stakeKeysOf (why : UInt64) (file : ByteArray) (most : Nat) : String × ByteArray :=
  if why == 2 then ("stake-keys.bin is missing, which a saved state always has beside its bank.bin", ByteArray.empty)
  else if why != 0 then (s!"stake-keys.bin cannot be read (errno {why})", ByteArray.empty)
  else if file.size > most then (s!"stake-keys.bin is longer than it may be ({most} bytes)", ByteArray.empty)
  else if file.size % 32 != 0 then (s!"stake-keys.bin is not whole addresses ({file.size} bytes)", ByteArray.empty)
  else ("", file)

/-- The stakes of the validators in an epoch's stakes as a file (`Snapshot.EpochStakes.toBytes`: each 160 bytes
from the 16th, its stake at 64), added up as the epoch's turn adds them up for the total it writes beside them. -/
def stakeSum (file : ByteArray) : UInt64 := Id.run do
  let mut sum : UInt64 := 0
  for k in [0:(file.size - 16) / 160] do
    sum := sum + Wire.u64 file (16 + 160 * k + 64)
  return sum

/-- Whether `stakes-{epoch}.bin`, as `Sys.readFileOrWhy` read it (asked for one byte more than `most`), holds the
stakes of `epoch`. No file is an epoch whose turn has not come yet: ("", false). Otherwise it must be read whole
and be what an epoch's turn writes (`Snapshot.EpochStakes.toBytes`): the epoch, which must be `epoch`, the
total, and 160 bytes for each validator, whose stakes add up to the total (a file cut short where one validator
ends and the next begins is whole in its length, but not in that). Returns what is wrong ("" if nothing) and whether it is there. -/
def stakesOf (epoch : UInt64) (why : UInt64) (file : ByteArray) (most : Nat) : String × Bool :=
  if why == 2 then ("", false)
  else if why != 0 then (s!"stakes-{epoch}.bin cannot be read (errno {why})", false)
  else if file.size > most then (s!"stakes-{epoch}.bin is longer than it may be ({most} bytes)", false)
  else if file.size < 16 || (file.size - 16) % 160 != 0 then
    (s!"stakes-{epoch}.bin is not an epoch's stakes ({file.size} bytes)", false)
  else if Wire.u64 file 0 != epoch then
    (s!"stakes-{epoch}.bin holds the stakes of epoch {Wire.u64 file 0}", false)
  else
    let sum := stakeSum file
    if sum != Wire.u64 file 8 then
      (s!"stakes-{epoch}.bin is damaged or cut short: its validators' stakes add up to {sum}, not to the total it gives, {Wire.u64 file 8}", false)
    else ("", true)

/-- Whether the share bounds of `rewards.bin` (`shares` of them, 8 bytes each from byte `at_`) never go back. -/
def sharesInOrder (file : ByteArray) (at_ shares : Nat) : Bool := Id.run do
  for k in [1:shares] do
    if Wire.u64 file (at_ + 8 * k) < Wire.u64 file (at_ + 8 * (k - 1)) then
      return false
  return true

/-- The tag of `rewards.bin` as an epoch's turn writes it, and the length of its head: the tag, then the payout it
records as the EpochRewards sysvar does (from which block height, over how many blocks, and the parent blockhash
that seeds the partition hasher: the sysvar's first 48 bytes). -/
def rewardsTag : ByteArray := "LSREWD01".toUTF8
def rewardsHead : Nat := 56

/-- `rewards.bin` as an epoch's turn writes it: the head (`rewardsTag`, then the first 48 bytes of the
EpochRewards sysvar's data, `record`, as the turn leaves it), the count of share bounds, the bounds
(`owingFrom`), and the rewards (`owing`). -/
def rewardsFile (record : ByteArray) (owingFrom : Array UInt64) (owing : ByteArray) : ByteArray := Id.run do
  let mut b := Wire.putU64 (rewardsTag ++ record.extract 0 48) owingFrom.size.toUInt64
  for from_ in owingFrom do
    b := Wire.putU64 b from_
  return b ++ owing

/-- The share bounds and the rewards of a `rewards.bin` that `rewardsOf` took. -/
def rewardsParts (file : ByteArray) : Array UInt64 × ByteArray := Id.run do
  let shares := (Wire.u64 file rewardsHead).toNat
  let mut bounds : Array UInt64 := Array.emptyWithCapacity shares
  for k in [0:shares] do
    bounds := bounds.push (Wire.u64 file (rewardsHead + 8 + 8 * k))
  return (bounds, file.extract (rewardsHead + 8 + 8 * shares) file.size)

/-- The stake rewards still being paid, from `rewards.bin` as `Sys.readFileOrWhy` read it (asked for one byte
more than `most`): read only when the EpochRewards sysvar (`record`, its data in the saved state) says they are
being paid, so it must be there (the epoch's turn writes it before any state after the turn is saved). It is
what the turn writes (`rewardsFile`): the head, the count of share bounds, the bounds, and the rewards, 56 bytes
each.

* It must be the payout the saved state is in: its head must be the sysvar's (from which block height, over how
  many blocks, from which parent blockhash). Each turn writes the file anew, before the state saved next, so a
  state saved during one epoch's payout and a file of a later epoch's can be found together; paying those
  rewards would not be what the chain pays.
* Block `k` of the payout pays the rewards from bound `k` to bound `k + 1`, and the last block clears what is
  owed: so the bounds, one more than the blocks, must start at the first reward, never go back, and end at the
  last. Bounds that stopped short would leave the rewards past them unpaid.

Returns what is wrong ("" if nothing). -/
def rewardsOf (why : UInt64) (file : ByteArray) (most : Nat) (record : ByteArray) : String :=
  let at_ := rewardsHead + 8
  if why == 2 then "the epoch's stake rewards are being paid, but rewards.bin, which records them, is missing"
  else if why != 0 then s!"rewards.bin cannot be read (errno {why})"
  else if file.size > most then s!"rewards.bin is longer than it may be ({most} bytes)"
  else if file.size < 8 || file.extract 0 8 != rewardsTag then
    s!"rewards.bin is not one this client writes ({file.size} bytes, without its tag): it does not say which payout it holds"
  else if file.size < at_ then s!"rewards.bin is cut short ({file.size} bytes)"
  else if record.size < 48 || file.extract 8 rewardsHead != record.extract 0 48 then
    s!"rewards.bin holds another payout than the saved state's: from block height {Wire.u64 file 8} over {Wire.u64 file 16} blocks, where the EpochRewards sysvar says from {Wire.u64 record 0} over {Wire.u64 record 8}{if Wire.u64 file 8 == Wire.u64 record 0 && Wire.u64 file 16 == Wire.u64 record 8 then ", from another parent blockhash" else ""}"
  else
    let shares := Wire.u64 file rewardsHead
    if shares > (file.size / 8).toUInt64 || at_ + 8 * shares.toNat > file.size then
      s!"rewards.bin is cut short: {shares} shares, {file.size} bytes"
    else if (file.size - at_ - 8 * shares.toNat) % 56 != 0 then
      s!"rewards.bin is damaged: its rewards are not whole ({file.size - at_ - 8 * shares.toNat} bytes)"
    else
      let rows := ((file.size - at_ - 8 * shares.toNat) / 56).toUInt64
      if shares < 2 then s!"rewards.bin is damaged: {shares} share bound(s), where a payout of one block has two"
      else if shares != Wire.u64 record 8 + 1 then
        s!"rewards.bin is damaged: {shares} share bounds, for a payout over {Wire.u64 record 8} blocks"
      else if Wire.u64 file at_ != 0 then s!"rewards.bin is damaged: its first block pays from reward {Wire.u64 file at_}, not from the first"
      else if !sharesInOrder file at_ shares.toNat then "rewards.bin is damaged: its share bounds go back"
      else if Wire.u64 file (at_ + 8 * (shares.toNat - 1)) != rows then
        s!"rewards.bin is damaged: its blocks pay {Wire.u64 file (at_ + 8 * (shares.toNat - 1))} of its rewards, but it holds {rows}"
      else ""

/-- What a run that starts from the snapshot does when the snapshot's EpochRewards sysvar (`record`, its data) says
the stake rewards of the epoch that ended are being paid: it stops, with what is wrong ("" if they are not). Agave
works out again what is still owed when it loads such a snapshot (`recalculate_partitioned_rewards_if_active`);
this client keeps what an epoch's turn works out (`rewards.bin`, read only going on from a saved state) and
cannot, so going on would pay none of it and leave the sysvar active: every bank hash from the next block that
pays would differ from Agave's. -/
def payoutAtStart (record : ByteArray) : String :=
  if record.size >= 81 && Wire.u8 record 80 == 1 then
    s!"was taken while an epoch's stake rewards were being paid (the EpochRewards sysvar is active: from block height {Wire.u64 record 0}, over {Wire.u64 record 8} blocks), and this client cannot work out again what is still owed: start from a snapshot taken before the epoch's first block, or after its rewards are paid"
  else ""

/-- The status cache of the last 151 blocks saved with the state of `slot` (`processed-{slot}.bin`, `StatusCache.save`),
as `Sys.readFileOrWhy` read it (asked for one byte more than `most`). A checkpoint writes it before every `bank.bin`,
named by the slot, so with a `bank.bin` of `slot` it must be there: no file is an error (a state saved before the
cache was kept, or one moved away), as are a file that cannot be read, one longer than `most`, and one that is not a
cache (`StatusCache.load`). Returns what is wrong ("" if nothing) and the cache. -/
def processedOf (slot : UInt64) (why : UInt64) (file : ByteArray) (most : Nat) : String × Array (Array UInt64) :=
  let name := s!"processed-{slot}.bin"
  if why == 2 then (s!"has a bank.bin of slot {slot} but no {name}, the transactions its last blocks processed (a state saved before they were kept: move it away to start from the snapshot)", Array.emptyWithCapacity 0)
  else if why != 0 then (s!"{name} cannot be read (errno {why})", Array.emptyWithCapacity 0)
  else if file.size > most then (s!"{name} is longer than it may be ({most} bytes)", Array.emptyWithCapacity 0)
  else
    let (wrong, kept) := StatusCache.load file
    if wrong != "" then (s!"{name} {wrong}", Array.emptyWithCapacity 0) else ("", kept)

/-- The snapshot's status cache (`status_cache.bin`, which `leansol snapshot` extracts beside `manifest.bin`), as
`Sys.readFileOrWhy` read it (asked for one byte more than `most`), for a run that starts from the snapshot. A
snapshot always holds one, so no file is an error, as are a file that cannot be read, one longer than `most`, and
one that is not a status cache as Agave writes it (`StatusCache.parse`). Returns what is wrong ("" if nothing)
and the cache. -/
def statusCacheOf (why : UInt64) (file : ByteArray) (most : Nat) : String × StatusCache.Cache :=
  if why == 2 then ("status_cache.bin is missing, which every snapshot has (extract the snapshot again)", StatusCache.empty)
  else if why != 0 then (s!"status_cache.bin cannot be read (errno {why})", StatusCache.empty)
  else if file.size > most then (s!"status_cache.bin is longer than this client reads ({most} bytes)", StatusCache.empty)
  else
    let (wrong, cache) := StatusCache.parse file
    if wrong != "" then (s!"status_cache.bin {wrong}", StatusCache.empty) else ("", cache)

end Resume
