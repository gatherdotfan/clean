import Crypto.Sha256
import Solana.Wire
import Solana.LtHash
import Solana.SlotTime
import Solana.EpochSchedule

/-!
# Snapshots

A snapshot is the whole state of the chain at one slot: an archive holding a
*manifest* (the bank: slot, hashes, the stake of every validator, and the
lattice hash of all accounts) and then the accounts themselves, in files
named `accounts/<slot>.<id>` after the slot each was last written in.

This module reads the manifest and the account files. Neither is trusted:
the accounts must hash to the manifest's lattice hash, whose checksum is the
hash in the snapshot's name, the value validators announce in gossip.
-/

namespace Snapshot

-- ------------------------------------------------------------ account files

/-- One stored account, located in a buffer. -/
structure Stored where
  /-- false when the buffer does not hold the whole record from the offset given -/
  ok : Bool
  /-- offsets of the address, the owner and the data -/
  pubkey : Nat
  owner : Nat
  data : Nat
  dataLen : Nat
  lamports : UInt64
  rentEpoch : UInt64
  executable : Bool
  /-- offset of the next record: records are aligned to 8 bytes -/
  next : Nat
  deriving Inhabited

/-- Bytes before an account's data: write version (unused), data length,
address; lamports, rent epoch, owner, executable flag and padding; and an
unused hash. -/
def headerSize : Nat := 136

/-- The largest account there can be. -/
def maxData : Nat := 10485760

/-- Reads the record at `o`, which must end by `limit` (the end of the
file, or of what has been read of it). With `ok` false, `dataLen` says
whether more bytes could help: it is `Wire.bad` when the record is not valid
at all. -/
def stored (b : ByteArray) (o limit : Nat) : Stored := Id.run do
  if limit < headerSize || o > limit - headerSize then
    return ⟨false, 0, 0, 0, 0, 0, 0, false, 0⟩
  let dataLen := (Wire.u64 b (o + 8)).toNat
  if dataLen > maxData then
    return ⟨false, 0, 0, 0, Wire.bad, 0, 0, false, 0⟩
  if o + headerSize + dataLen > limit then
    return ⟨false, 0, 0, 0, dataLen, 0, 0, false, 0⟩
  -- the next record starts at a multiple of eight bytes from this one
  let span := headerSize + dataLen + 7
  return ⟨true, o + 16, o + 64, o + headerSize, dataLen, Wire.u64 b (o + 48), Wire.u64 b (o + 56), Wire.u8 b (o + 96) != 0,
    o + span - span % 8⟩

/-- What the decimal number `slot` becomes with the digit `digit` written after it. Past the largest a `UInt64`
holds, that largest (no slot is near it), not what is left once it wraps around, which may be any slot at all. -/
def moreDigit (slot digit : UInt64) : UInt64 :=
  if slot > 1844674407370955160 then 0xFFFFFFFFFFFFFFFF else slot * 10 + digit

/-- The slot in the name of an account file, `accounts/<slot>.<id>`; `none` for any other name. -/
def fileSlot (name : String) : Option UInt64 := Id.run do
  let b := name.toUTF8
  if b.size < 12 || !(Wire.eqAt b 0 "accounts/".toUTF8 0 9) then
    return none
  let mut slot : UInt64 := 0
  let mut o := 9
  while o < b.size && Wire.u8 b o >= 48 && Wire.u8 b o <= 57 do
    slot := moreDigit slot (Wire.u8 b o - 48)
    o := o + 1
  if o == 9 || o >= b.size - 1 || Wire.u8 b o != 46 then
    return none
  for h : i in [o + 1:b.size] do
    if b[i] < 48 || b[i] > 57 then
      return none
  return some slot

/-- The slot and hash in an archive's name, `snapshot-<slot>-<hash>.tar.zst`; slot 0 and "" if it is not named so. -/
def nameParts (name : String) : UInt64 × String := Id.run do
  let b := name.toUTF8
  let front := "snapshot-".toUTF8
  if b.size < 20 || !(Wire.eqAt b 0 front 0 9) then
    return (0, "")
  let mut o := 9
  let mut slot : UInt64 := 0
  for h : k in [9:b.size] do
    let c := b[k]'h.upper
    if c < 48 || c > 57 then
      break
    slot := moreDigit slot (c - 48).toUInt64
    o := k + 1
  if h : o ≠ 9 ∧ o < b.size then
    if b[o]'h.right == 45 then
      let mut stop := o + 1
      for h : k in [o + 1:b.size] do
        if b[k]'h.upper == 46 then
          break
        stop := k + 1
      return (slot, String.fromUTF8! (b.extract (o + 1) stop))
  return (0, "")

/-- The slots and hash in an incremental snapshot's name, `incremental-snapshot-<base>-<slot>-<hash>.tar.zst`
(Agave's `INCREMENTAL_SNAPSHOT_ARCHIVE_FILENAME_REGEX`): the slot of the full snapshot it is built on, its own
slot, and its hash; zeros and "" if it is not named so. -/
def incrementalParts (name : String) : UInt64 × UInt64 × String := Id.run do
  let b := name.toUTF8
  let front := "incremental-".toUTF8
  if b.size < 12 || !(Wire.eqAt b 0 front 0 12) then
    return (0, 0, "")
  -- what follows is named as a full snapshot is, with the base slot before the slot
  let (base, rest) := nameParts (String.fromUTF8! (b.extract 12 b.size))
  let (slot, hash) := nameParts s!"snapshot-{rest}.tar.zst"
  if base == 0 || slot == 0 || hash == "" then
    return (0, 0, "")
  return (base, slot, hash)

-- ---------------------------------------------------------------- manifest

/-- A validator's vote account as an epoch's stakes record it. -/
structure Voter where
  vote : ByteArray
  node : ByteArray
  stake : UInt64
  /-- the validator's BLS key (48 bytes), with which it signs its votes; empty if its vote account has none -/
  bls : ByteArray
  /-- the address its vote account names to receive its share of block fees; empty in older layouts, where the identity receives it -/
  collector : ByteArray
  /-- what it keeps of its stakers' rewards, in hundredths of a percent -/
  commission : UInt64
  deriving Inhabited

/-- The stakes that decide who leads and whose votes count during one epoch. -/
structure EpochStakes where
  epoch : UInt64
  total : UInt64
  voters : Array Voter
  deriving Inhabited

/-- `x` if it is `n` bytes long, else `n` zeros (`EpochStakes.toBytes`). -/
def fixedWidth (x : ByteArray) (n : Nat) : ByteArray := Id.run do
  if x.size == n then
    return x
  let mut b := ByteArray.emptyWithCapacity n
  for _ in [0:n] do
    b := b.push 0
  return b

/-- An epoch's stakes as a file (the executor leaves one at each epoch's turn): the epoch, the total, and for
each validator 160 bytes: its vote account, identity, stake, commission, BLS key (48) and fee collector (32).

A validator may lack a BLS key (its vote account has none) or a collector (an older layout): zeros stand there,
and the top bits of its commission's word say so (bit 63: no BLS key; bit 62: no collector; a commission is at
most 10,000), so that every record is 160 bytes whatever its validator lacks. A file written before these bits,
whose validators all had both (a turn writes only the validators it admits, each with both), reads as it did.
A key or a collector of another length is one no reader uses (`Alpenglow.ranks` passes over a key that is not
48 bytes, the leader schedule a collector that is not 32) and is written as none. -/
def EpochStakes.toBytes (e : EpochStakes) : ByteArray := Id.run do
  let mut b := Wire.putU64 (Wire.putU64 (ByteArray.emptyWithCapacity (16 + 160 * e.voters.size)) e.epoch) e.total
  for v in e.voters do
    let lacks : UInt64 := (if v.bls.size == 48 then 0 else 0x8000000000000000) ||| (if v.collector.size == 32 then 0 else 0x4000000000000000)
    b := Wire.putU64 (Wire.putU64 ((b ++ fixedWidth v.vote 32) ++ fixedWidth v.node 32) v.stake) ((v.commission &&& 0x3FFFFFFFFFFFFFFF) ||| lacks)
    b := (b ++ fixedWidth v.bls 48) ++ fixedWidth v.collector 32
  return b

def EpochStakes.ofBytes (b : ByteArray) : EpochStakes := Id.run do
  let mut voters : Array Voter := Array.emptyWithCapacity (b.size / 160)
  for k in [0:(b.size - 16) / 160] do
    let o := 16 + 160 * k
    let word := Wire.u64 b (o + 72)
    let bls := if word &&& 0x8000000000000000 != 0 then ByteArray.empty else b.extract (o + 80) (o + 128)
    let collector := if word &&& 0x4000000000000000 != 0 then ByteArray.empty else b.extract (o + 128) (o + 160)
    voters := voters.push ⟨b.extract o (o + 32), b.extract (o + 32) (o + 64), Wire.u64 b (o + 64), bls, collector,
      word &&& 0x3FFFFFFFFFFFFFFF⟩
  return ⟨Wire.u64 b 0, Wire.u64 b 8, voters⟩

structure Manifest where
  error : String
  slot : UInt64
  parentSlot : UInt64
  /-- the bank hash of the slot, and of its parent -/
  hash : ByteArray
  parentHash : ByteArray
  /-- the most recent blockhash -/
  blockhash : ByteArray
  blockHeight : UInt64
  /-- the slot's epoch, by the bank's epoch schedule -/
  epoch : UInt64
  /-- every lamport in existence -/
  capitalization : UInt64
  /-- the bytes of data in all accounts together -/
  accountsDataLen : UInt64
  transactionCount : UInt64
  signatureCount : UInt64
  tickHeight : UInt64
  ticksPerSlot : UInt64
  /-- 0 when hashing is off (test clusters) -/
  hashesPerTick : UInt64
  lamportsPerSignature : UInt64
  slotsPerEpoch : UInt64
  leaderScheduleOffset : UInt64
  warmup : Bool
  firstNormalEpoch : UInt64
  firstNormalSlot : UInt64
  leader : ByteArray
  /-- recent blockhashes still valid for transactions: count -/
  blockhashes : Nat
  /-- the queue of recent blockhashes: 56 bytes each (hash, lamports per signature, position, timestamp) -/
  queue : ByteArray
  /-- the position of the newest blockhash in the queue's numbering -/
  lastHashIndex : UInt64
  /-- vote accounts and stake delegations in the bank's current stakes -/
  voteAccounts : Nat
  delegations : Nat
  /-- the stakes of the epochs around the snapshot -/
  epochStakes : Array EpochStakes
  /-- the lattice hash of all accounts: 2048 bytes, or empty if the snapshot has none -/
  ltHash : ByteArray
  /-- the block's identifier, if recorded -/
  blockId : ByteArray
  /-- inflation: its initial and terminal rates, the taper, the foundation's share and term (doubles) -/
  inflation : ByteArray
  /-- the address of every delegated stake account (32 bytes each) -/
  stakeKeys : ByteArray
  /-- how long a slot lasts now (nanoseconds), and the slots in a year (a double) -/
  nsPerSlot : UInt64
  perYear : UInt64
  /-- how long slots lasted and will last (`SlotTime`): until the features are read, only the regime in
  force -/
  regimes : Array SlotTime.Regime
  /-- the fee rate governor (33 bytes: the target lamports a signature and signatures a slot, the minimum
  and maximum, the burn percent); `lamportsPerSignature` is the bank's own number from it -/
  governor : ByteArray
  /-- the slot inflation's years are counted from (`Epoch.inflationFrom`): 0 until the features are read -/
  inflationFrom : UInt64
  /-- the hard forks the bank knows: 16 bytes each (the slot of the fork, and how many there were at it) -/
  hardForks : ByteArray
  /-- the blockhash queue's maximum age (`max_age`): how far behind the newest an entry may be kept -/
  maxAge : UInt64
  deriving Inhabited

def Manifest.failed (why : String) : Manifest :=
  ⟨why, 0, 0, ByteArray.empty, ByteArray.empty, ByteArray.empty, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false, 0, 0, ByteArray.empty,
    0, ByteArray.empty, 0, 0, 0, Array.emptyWithCapacity 0, ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty,
    0, 0, Array.emptyWithCapacity 0, ByteArray.empty, 0, ByteArray.empty, 0⟩

/-- Reads a map of vote accounts (address, stake, account). Returns the offset after it, and the voters
with stake if `keep` is set. An account is: lamports, data (length-prefixed), owner, executable, rent epoch. -/
def voteAccounts (b : ByteArray) (start : Nat) (keep : Bool) : Nat × Array Voter × Nat := Id.run do
  if start > b.size || start + 8 > b.size then
    return (Wire.bad, Array.emptyWithCapacity 0, 0)
  let n := (Wire.u64 b start).toNat
  let mut o := start + 8
  let mut voters : Array Voter := Array.emptyWithCapacity (if keep then n else 0)
  for _ in [0:n] do
    if o > b.size || o + 56 > b.size then
      return (Wire.bad, voters, 0)
    let stake := Wire.u64 b (o + 32)
    let dataLen := (Wire.u64 b (o + 48)).toNat
    let data := o + 56
    if dataLen > b.size || data + dataLen + 41 > b.size then
      return (Wire.bad, voters, 0)
    -- a vote account's data begins with a version number and the validator's identity
    if keep && stake != 0 && dataLen >= 36 then
      -- (in the current layout of a vote account, an optional BLS key follows four addresses and three numbers)
      let bls := if Wire.u32 b data == 3 && dataLen >= 193 && Wire.u8 b (data + 144) == 1 then b.extract (data + 145) (data + 193) else ByteArray.empty
      let collector := if Wire.u32 b data == 3 && dataLen >= 132 then b.extract (data + 100) (data + 132) else ByteArray.empty
      let commission := if Wire.u32 b data == 3 && dataLen >= 134 then Wire.u16 b (data + 132) else if dataLen > 68 then 100 * Wire.u8 b (data + 68) else 0
      voters := voters.push ⟨b.extract o (o + 32), b.extract (data + 4) (data + 36), stake, bls, collector, commission⟩
    o := data + dataLen + 41
  return (o, voters, n)

/-- Skips `Stakes` after its vote accounts: delegations of `size` bytes each, two numbers, and the stake history. -/
def restOfStakes (b : ByteArray) (o size : Nat) : Nat :=
  Wire.skipVec b (Wire.adv b (Wire.skipVec b o size) 16) 32

def parse (b : ByteArray) : Manifest := Id.run do
  -- the blockhash queue: index of the last hash, the last hash, a map of hashes, the maximum age
  if b.size < 64 then
    return Manifest.failed "manifest too short"
  let mut o := 8
  let mut blockhash := ByteArray.empty
  if Wire.u8 b o == 1 then
    blockhash := b.extract (o + 1) (o + 33)
    o := o + 33
  else
    o := o + 1
  let blockhashes := (Wire.u64 b o).toNat
  let lastHashIndex := Wire.u64 b 0
  let queueAt := o + 8
  let queueEnd := Wire.skipVec b o 56
  let maxAge := if Wire.ok (Wire.adv b queueEnd 8) then Wire.u64 b queueEnd else 0
  o := Wire.adv b queueEnd 8
  let queue := if Wire.ok o then b.extract queueAt queueEnd else ByteArray.empty
  -- ancestors
  o := Wire.skipVec b o 16
  if o > b.size || o + 72 > b.size then
    return Manifest.failed "manifest: blockhash queue does not parse"
  let hash := b.extract o (o + 32)
  let parentHash := b.extract (o + 32) (o + 64)
  let parentSlot := Wire.u64 b (o + 64)
  -- hard forks
  let forksAt := o + 72
  o := Wire.skipVec b forksAt 16
  if o > b.size || o + 41 > b.size then
    return Manifest.failed "manifest: hard forks do not parse"
  let hardForks := b.extract (forksAt + 8) o
  let transactionCount := Wire.u64 b o
  let tickHeight := Wire.u64 b (o + 8)
  let signatureCount := Wire.u64 b (o + 16)
  let capitalization := Wire.u64 b (o + 24)
  o := o + 40
  let mut hashesPerTick : UInt64 := 0
  if Wire.u8 b o == 1 then
    hashesPerTick := Wire.u64 b (o + 1)
    o := o + 9
  else
    o := o + 1
  if o + 330 > b.size then
    return Manifest.failed "manifest too short"
  let ticksPerSlot := Wire.u64 b o
  -- nanoseconds per slot (a u128: more than 2^64 is no slot), genesis time, slots per year
  let nsPerSlot := if Wire.u64 b (o + 16) == 0 then Wire.u64 b (o + 8) else 0xFFFFFFFFFFFFFFFF
  let perYear := Wire.u64 b (o + 32)
  let accountsDataLen := Wire.u64 b (o + 40)
  let slot := Wire.u64 b (o + 48)
  -- (o + 56: the epoch field, unused since Agave 4)
  let blockHeight := Wire.u64 b (o + 64)
  let leader := b.extract (o + 72) (o + 104)
  -- (collector fees, fee calculator, fee rate governor 33, collected rent, rent collector 66)
  let governor := b.extract (o + 120) (o + 153)
  o := o + 104 + 16 + 33 + 8 + 66
  let slotsPerEpoch := Wire.u64 b o
  let leaderScheduleOffset := Wire.u64 b (o + 8)
  let warmup := Wire.u8 b (o + 16) != 0
  let firstNormalEpoch := Wire.u64 b (o + 17)
  let firstNormalSlot := Wire.u64 b (o + 25)
  -- (inflation: six numbers)
  let inflation := b.extract (o + 33) (o + 73)
  o := o + 33 + 48
  -- the bank's stakes
  let (afterVotes, _, voteCount) := voteAccounts b o false
  if afterVotes > b.size || afterVotes + 8 > b.size then
    return Manifest.failed "manifest: vote accounts do not parse"
  let delegations := (Wire.u64 b afterVotes).toNat
  o := restOfStakes b afterVotes 96
  -- (each delegation is the stake account's address and 64 bytes that the account itself also holds)
  -- (if the stakes parse, there are no more delegations than bytes)
  let found := Wire.ok o && delegations <= b.size
  let mut stakeKeys := ByteArray.emptyWithCapacity (if found then 32 * delegations else 0)
  if found then
    for k in [0:delegations] do
      stakeKeys := b.copySlice (afterVotes + 8 + 96 * k) stakeKeys stakeKeys.size 32
  -- three unused collections, then the old place of the epoch stakes, which must be empty
  o := Wire.skipVec b (Wire.skipVec b (Wire.skipVec b o 32) 32) 40
  if o > b.size || o + 9 > b.size then
    return Manifest.failed "manifest: stakes do not parse"
  if Wire.u64 b o != 0 then
    return Manifest.failed "manifest: epoch stakes in the old format"
  o := o + 9
  -- the accounts database: a map of slot to storage files (no longer used), a version, the slot, hashes and statistics
  if o + 8 > b.size then
    return Manifest.failed "manifest too short"
  let storages := (Wire.u64 b o).toNat
  o := o + 8
  -- (a storage takes 16 bytes or more)
  if storages > b.size then
    return Manifest.failed "manifest: storage list does not parse"
  for _ in [0:storages] do
    o := Wire.skipVec b (Wire.adv b o 8) 16
    if !(Wire.ok o) then
      return Manifest.failed "manifest: storage list does not parse"
  if o > b.size || o + 120 > b.size then
    return Manifest.failed "manifest too short"
  if Wire.u64 b (o + 8) != slot then
    return Manifest.failed "manifest: the accounts database is for another slot"
  o := Wire.skipVec b (Wire.skipVec b (o + 120) 8) 40
  if o > b.size then
    return Manifest.failed "manifest: historical roots do not parse"
  -- fields added over time; a manifest may end before any of them
  let mut lamportsPerSignature : UInt64 := 0
  let mut epochStakes : Array EpochStakes := Array.emptyWithCapacity 8
  let mut ltHash := ByteArray.empty
  let mut blockId := ByteArray.empty
  if o + 8 <= b.size then
    lamportsPerSignature := Wire.u64 b o
    o := o + 8
  if o < b.size then
    o := if Wire.u8 b o == 1 then Wire.adv b o 89 else o + 1
  if o < b.size then
    o := if Wire.u8 b o == 1 then Wire.adv b o 33 else o + 1
  if o < b.size && o + 8 <= b.size then
    let n := (Wire.u64 b o).toNat
    o := o + 8
    for _ in [0:n] do
      if o > b.size || o + 12 > b.size then
        return Manifest.failed "manifest: epoch stakes do not parse"
      let forEpoch := Wire.u64 b o
      if Wire.u32 b (o + 8) != 0 then
        return Manifest.failed s!"manifest: epoch stakes in an unknown format ({Wire.u32 b (o + 8)})"
      let (afterVotes, voters, _) := voteAccounts b (o + 12) true
      -- delegations here carry one more number each; then the total, the nodes' vote accounts, the authorised voters
      o := restOfStakes b afterVotes 104
      if o > b.size || o + 16 > b.size || Wire.u64 b (o + 8) > b.size.toUInt64 then
        return Manifest.failed "manifest: epoch stakes do not parse"
      let total := Wire.u64 b o
      let nodes := (Wire.u64 b (o + 8)).toNat
      o := o + 16
      for _ in [0:nodes] do
        o := Wire.adv b (Wire.skipVec b (Wire.adv b o 32) 32) 8
      o := Wire.skipVec b o 64
      epochStakes := epochStakes.push ⟨forEpoch, total, voters⟩
  if !(Wire.ok o) then
    return Manifest.failed "manifest: epoch stakes do not parse"
  if o < b.size then
    if Wire.u8 b o == 1 then
      if o + 2049 > b.size then
        return Manifest.failed "manifest: lattice hash cut short"
      ltHash := b.extract (o + 1) (o + 2049)
      o := o + 2049
    else
      o := o + 1
  if o < b.size && Wire.u8 b o == 1 && o + 33 <= b.size then
    blockId := b.extract (o + 1) (o + 33)
  -- The epoch follows from the slot and the bank's epoch schedule, warm-up epochs included: Agave loads a
  -- snapshot's bank that way (`fields.epoch_schedule.get_epoch(slot)`), and 4.x writes 0 in the old epoch
  -- field (`unused_epoch`), which is therefore not read.
  let epoch := EpochSchedule.Schedule.epochOf ⟨slotsPerEpoch, firstNormalEpoch, firstNormalSlot⟩ slot
  return ⟨"", slot, parentSlot, hash, parentHash, blockhash, blockHeight, epoch, capitalization, accountsDataLen, transactionCount,
    signatureCount, tickHeight, ticksPerSlot, hashesPerTick, lamportsPerSignature, slotsPerEpoch, leaderScheduleOffset, warmup,
    firstNormalEpoch, firstNormalSlot, leader, blockhashes, queue, lastHashIndex, voteCount, delegations, epochStakes, ltHash, blockId, inflation, stakeKeys,
    nsPerSlot, perYear, #[⟨0, nsPerSlot, perYear⟩], governor, 0, hardForks, maxAge⟩

/-- How many hard forks `forks` (`Manifest.hardForks`: 16 bytes each, the slot and how many there were at it)
puts between a bank's parent slot and its own: those at a slot above `parent` and up to `slot`. When it is not
0, the bank hash takes it in (`HardForks::get_hash_data`: the count as 8 bytes, hashed after the rest). -/
def forksCrossed (forks : ByteArray) (parent slot : UInt64) : UInt64 := Id.run do
  let mut n : UInt64 := 0
  for i in [0:forks.size / 16] do
    let at_ := Wire.u64 forks (16 * i)
    if parent < at_ && slot >= at_ then
      n := n + Wire.u64 forks (16 * i + 8)
  return n

/-- `hash`, a bank hash worked out from its parts, as the hard forks crossed (`forksCrossed`) leave it: as it
is if none, else hashed again with their count (`Bank::hash_internal_state`). -/
def withForks (hash : ByteArray) (forks : ByteArray) (parent slot : UInt64) : ByteArray :=
  let n := forksCrossed forks parent slot
  if n == 0 then hash else Sha256.hash (hash ++ Wire.putU64 (ByteArray.emptyWithCapacity 8) n)

/-- The slot of the last hard fork at or below `slot`, 0 if none (what the `LastRestartSlot` sysvar holds:
`Bank::update_last_restart_slot`). -/
def lastRestart (forks : ByteArray) (slot : UInt64) : UInt64 := Id.run do
  let mut last : UInt64 := 0
  for i in [0:forks.size / 16] do
    let at_ := Wire.u64 forks (16 * i)
    if at_ <= slot && at_ > last then
      last := at_
  return last

end Snapshot
