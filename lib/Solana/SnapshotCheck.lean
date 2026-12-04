import Crypto.Sha256
import Solana.Wire
import Solana.EpochSchedule
import Solana.Snapshot
import Solana.StatusCache

/-!
# What a snapshot's manifest says, checked

A load checks the accounts against the manifest's lattice hash and supply, and the lattice hash against
the archive's name (whose hash is that lattice hash's checksum, so the name covers the accounts, not the
manifest). The rest of the manifest, and the status cache beside it, are checked here, each part against
what is already trusted:

* **the bank hash** is recomputed from the manifest's parts, as Agave freezes a bank
  (`Bank::hash_internal_state`, `runtime/src/bank.rs:5388`): SHA-256 of the parent's bank hash, the
  signature count and the last blockhash, then of that and the 2048 bytes of the lattice hash, then, at a
  hard fork, of that and the number of forks (`HardForks::get_hash_data`). Equal to the manifest's, it ties
  the parent's hash, the signature count, the last blockhash and the hard forks to the lattice hash.
  (Agave does not recompute it when it loads a snapshot: this is a check of our own, exact by construction.)
* **the blockhash queue** (`BlockhashQueue`, `accounts-db/src/blockhash_queue.rs`) must be one
  `register_hash` and `purge` leave: the last blockhash in it at the last index, no index past that one or
  more than `max_age` behind it, no index or hash twice, at most `max_age + 1` entries, the newest one's
  fee that of the bank (`register_tick` registers each hash with the bank's `lamports_per_signature`,
  `bank.rs:3617`). And its newest 150 entries, hash and fee, must be those the RecentBlockhashes sysvar
  holds (written from the queue after every hash registered, `bank.rs:3618`, newest first, at most
  `MAX_ENTRIES` = 150): the sysvar is an account, covered by the lattice hash.
* **the status cache** must pass what Agave checks when it loads one (`verify_slot_deltas`,
  `runtime/src/snapshot_bank_utils.rs:522`): at most 300 slots, each a root, none past the bank's slot,
  none twice; every one of them in the SlotHistory sysvar (an account too), and every one of the newest
  300 the SlotHistory has, in it.
* **the epoch stakes** must be those Agave requires (`verify_epoch_stakes`, `snapshot_bank_utils.rs:642`):
  every epoch from the bank's to its leader schedule's, and none past that.

What stays unchecked until replay: the blockhash queue's entries older than the newest 150 (their fees and
hashes; a transaction may name only the newest 151), their timestamps, the one entry 150 behind, and the
keys and results in the status cache under each slot (Agave checks those no further either). A block that
the chain made final over a bank whose state differs gets a bank hash the chain's footer does not state,
and the executor stops there.
-/

namespace SnapshotCheck

/-- The bank hash of the manifest's bank, from its parts (`Bank::hash_internal_state`). -/
def bankHash (m : Snapshot.Manifest) : ByteArray := Id.run do
  let inner := Sha256.hash (m.parentHash ++ Wire.putU64 (ByteArray.emptyWithCapacity 8) m.signatureCount ++ m.blockhash)
  let mut h := Sha256.hash (inner ++ m.ltHash)
  -- (`HardForks::get_hash_data`: the forks at a slot after the parent's, up to this one)
  let mut forks : UInt64 := 0
  for i in [0:m.hardForks.size / 16] do
    let at_ := Wire.u64 m.hardForks (16 * i)
    if m.parentSlot < at_ && m.slot >= at_ then
      forks := forks + Wire.u64 m.hardForks (16 * i + 8)
  if forks > 0 then
    h := Sha256.hash (h ++ Wire.putU64 (ByteArray.emptyWithCapacity 8) forks)
  return h

/-- What is wrong with the manifest's bank hash ("" if nothing): it must be the one its parts give. -/
def checkBankHash (m : Snapshot.Manifest) : String :=
  if m.hash.size != 32 || m.parentHash.size != 32 then "the manifest's bank hashes do not parse"
  else if m.blockhash.size != 32 then "the manifest has no last blockhash"
  else if m.ltHash.size != 2048 then "the manifest records no lattice hash"
  else if bankHash m != m.hash then
    "the manifest's bank hash is not the one its parent's hash, signature count, last blockhash and lattice hash give"
  else ""

/-- The queue's entries (56 bytes each: the hash, its fee a signature, its index, a timestamp). -/
def entries (m : Snapshot.Manifest) : Nat := m.queue.size / 56
-- (an entry past the end reads as no hash, fee and index 0)
def hashAt (m : Snapshot.Manifest) (i : Nat) : ByteArray :=
  if i >= m.queue.size then ByteArray.empty else m.queue.extract (56 * i) (56 * i + 32)
def feeAt (m : Snapshot.Manifest) (i : Nat) : UInt64 :=
  if i >= m.queue.size then 0 else Wire.u64 m.queue (56 * i + 32)
def indexAt (m : Snapshot.Manifest) (i : Nat) : UInt64 :=
  if i >= m.queue.size then 0 else Wire.u64 m.queue (56 * i + 40)

/-- What is wrong with the blockhash queue on its own ("" if nothing). -/
def checkQueue (m : Snapshot.Manifest) : String := Id.run do
  let n := entries m
  if m.blockhashes > m.queue.size || n == 0 then
    return "the blockhash queue does not parse"
  if m.queue.size != 56 * m.blockhashes then
    return "the blockhash queue does not parse"
  if m.maxAge == 0 then
    return "the blockhash queue's maximum age is 0"
  if n.toUInt64 > m.maxAge + 1 then
    return s!"the blockhash queue holds {n} hashes, more than its maximum age ({m.maxAge}) allows"
  if m.blockhash.size != 32 then
    return "the blockhash queue has no last blockhash"
  let last := m.lastHashIndex
  let mut newest := n
  for i in [0:n] do
    let at_ := indexAt m i
    if at_ > last then
      return s!"the blockhash queue has a hash at index {at_}, past its last ({last})"
    if last - at_ > m.maxAge then
      return s!"the blockhash queue has a hash at index {at_}, more than {m.maxAge} behind its last ({last})"
    for j in [0:i] do
      if indexAt m j == at_ then
        return s!"the blockhash queue has two hashes at index {at_}"
      if hashAt m j == hashAt m i then
        return "the blockhash queue has a hash twice"
    if at_ == last then
      newest := i
  if newest == n || hashAt m newest != m.blockhash then
    return "the blockhash queue's last blockhash is not its newest entry"
  if feeAt m newest != m.lamportsPerSignature then
    return s!"the blockhash queue's newest entry has a fee of {feeAt m newest} lamports a signature, the bank {m.lamportsPerSignature}"
  return ""

/-- The queue's entries by index, newest first (its indices differ, as `checkQueue` makes sure). -/
def newestFirst (m : Snapshot.Manifest) : Array Nat := Id.run do
  let n := entries m
  let mut order : Array Nat := Array.emptyWithCapacity n
  -- (at most 301 entries: picking the newest below the last one picked each time is quick enough)
  let mut below : UInt64 := 0xFFFFFFFFFFFFFFFF
  let mut more := true
  for _ in [0:n] do
    if more then
      let mut best := n
      for i in [0:n] do
        let at_ := indexAt m i
        if at_ < below && (best == n || at_ > indexAt m best) then
          best := i
      if best < n then
        order := order.push best
        below := indexAt m best
      else
        more := false
  return order

/-- What is wrong with the blockhash queue against the RecentBlockhashes sysvar's data `data` ("" if
nothing): the sysvar lists the queue's newest 150 entries, newest first, each a hash and its fee. -/
def checkRecent (m : Snapshot.Manifest) (data : ByteArray) : String := Id.run do
  if data.size < 8 then
    return "the RecentBlockhashes sysvar is not in the accounts"
  let listed := Wire.u64 data 0
  let order := newestFirst m
  let want := min order.size 150
  if listed != want.toUInt64 || data.size < 8 + 40 * want then
    return s!"the RecentBlockhashes sysvar lists {listed} hashes, the blockhash queue's newest {want} expected"
  let mut k := 0
  for i in order do
    if k >= want then
      break
    if data.extract (8 + 40 * k) (8 + 40 * k + 32) != hashAt m i || Wire.u64 data (8 + 40 * k + 32) != feeAt m i then
      return s!"the blockhash queue's entry at index {indexAt m i} is not the RecentBlockhashes sysvar's"
    k := k + 1
  return ""

/-- SlotHistory (`solana-slot-history`): a million slots' bits, and the next slot. -/
def historyEntries : UInt64 := 1024 * 1024
def historySize : Nat := 131097

/-- Whether `slot` is found in the SlotHistory sysvar's data `h` (`SlotHistory::check` is `Found`). -/
def found (h : ByteArray) (next slot : UInt64) : Bool :=
  if slot >= next || slot < next - min next historyEntries then false
  else
    let bit := slot % historyEntries
    let word := (bit / 64).toNat
    if word >= 16384 then false
    else (Wire.u64 h (9 + 8 * word) >>> (bit % 64)) &&& 1 == 1

/-- What is wrong with the status cache `file` against the SlotHistory sysvar's data `history` ("" if
nothing): Agave's `verify_slot_deltas`. -/
def checkStatusCache (m : Snapshot.Manifest) (file history : ByteArray) : String := Id.run do
  let (wrong, _) := StatusCache.parse file
  if wrong != "" then
    return s!"the status cache {wrong}"
  let slots := StatusCache.slotsIn file
  if slots.size > 300 then
    return s!"the status cache holds {slots.size} slots, more than 300"
  let mut i := 0
  for p in slots do
    let slot := p.1
    if p.2 != 1 then
      return s!"the status cache's slot {slot} is not a root"
    if slot > m.slot then
      return s!"the status cache has slot {slot}, past the bank's ({m.slot})"
    let mut j := 0
    for q in slots do
      if j < i && q.1 == slot then
        return s!"the status cache has slot {slot} twice"
      j := j + 1
    i := i + 1
  -- the SlotHistory: Some(the words), their number, the number of bits, the next slot
  if history.size != historySize || Wire.u8 history 0 != 1 || Wire.u64 history 1 != historyEntries / 64
      || Wire.u64 history 131081 != historyEntries then
    return "the SlotHistory sysvar is not in the accounts, or does not parse"
  let next := Wire.u64 history 131089
  if next == 0 || next - 1 != m.slot then
    return s!"the SlotHistory sysvar's newest slot is {next - 1}, not the bank's ({m.slot})"
  for p in slots do
    let slot := p.1
    if !(found history next slot) then
      return s!"the status cache has slot {slot}, which the SlotHistory sysvar does not"
  -- every one of the newest 300 slots the SlotHistory has must be there (newest first, as the cache drops
  -- the oldest first)
  let oldest := next - min next historyEntries
  let mut s := next
  let mut seen := 0
  while s > oldest && seen < 300 do
    s := s - 1
    if found history next s then
      seen := seen + 1
      let mut there := false
      for p in slots do
        if p.1 == s then
          there := true
      if !there then
        return s!"the status cache lacks slot {s}, which the SlotHistory sysvar has"
  return ""

/-- The bank's leader schedule epoch (`EpochSchedule::get_leader_schedule_epoch`). -/
def leaderScheduleEpoch (m : Snapshot.Manifest) : UInt64 :=
  let s : EpochSchedule.Schedule := ⟨m.slotsPerEpoch, m.firstNormalEpoch, m.firstNormalSlot⟩
  if m.slot < m.firstNormalSlot || m.slotsPerEpoch == 0 then s.epochOf m.slot + 1
  else m.firstNormalEpoch + (m.slot - m.firstNormalSlot + m.leaderScheduleOffset) / m.slotsPerEpoch

/-- What is wrong with the manifest's epoch stakes ("" if nothing): Agave's `verify_epoch_stakes`. -/
def checkEpochStakes (m : Snapshot.Manifest) : String := Id.run do
  let most := leaderScheduleEpoch m
  for e in m.epochStakes do
    if e.epoch > most then
      return s!"the manifest has stakes for epoch {e.epoch}, past its leader schedule's ({most})"
  let mut e := m.epoch
  while e <= most do
    let mut there := false
    for x in m.epochStakes do
      if x.epoch == e then
        there := true
    if !there then
      return s!"the manifest has no stakes for epoch {e}"
    e := e + 1
  return ""

end SnapshotCheck
