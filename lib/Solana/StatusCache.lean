import Crypto.Blake3
import Solana.Wire
import Solana.Table

/-!
# The status cache a snapshot holds

A block another leader made is dead to Agave if one of its transactions was processed before (`AlreadyProcessed`):
Agave looks each one up in its status cache, of the last 300 rooted slots. Replay keeps its own of the blocks it
runs (`Chain.processed`, by `Leader.keys`); what came before the snapshot is in the snapshot's
`snapshots/status_cache` (`status_cache.bin` beside `manifest.bin`), which Agave puts back when it starts from one
(`snapshot_bank_utils.rs:253`, `StatusCache::append`). Without it, a transaction processed in the slots before the
snapshot, sent again in one of the first 151 blocks after it, would not be found.

The snapshot's entries cannot be turned into replay's own keys: Agave keeps, of each transaction, 20 bytes of its
message's hash (blake3 of "solana-tx-message-v1" and the message, `VersionedMessage::hash_raw_message`), taken
from a place each blockhash has, under the transaction's blockhash. So they are kept as Agave keeps them, and a
transaction is looked up as `StatusCache::get_status` does (`runtime/src/status_cache.rs:144-165`): the entries
of its blockhash, the 20 bytes of its message's hash from that blockhash's place (at most 11), and among them.

The file (`serde_snapshot/status_cache.rs`, wincode, laid out as bincode): a list of slots, each the slot (8
bytes), whether it is a root (1), and a map, each entry a blockhash (32), the place (8), and a list of the 20
bytes with the result of the transaction (`Result<(), TransactionError>`: 4 bytes, 0 or 1, then the error). -/

namespace StatusCache

/-- The bytes Agave keeps of each key (`CACHED_KEY_SIZE`). -/
def keySize : Nat := 20

/-- The last place 20 bytes may be taken from in a 32-byte hash (`max_key_index`: 32 - 21). -/
def lastPlace : Nat := 11

/-- What the snapshot's status cache holds under one blockhash: the place its keys are taken from (that of the
first entry for it, as `StatusCache::insert_with_slice` keeps), and the keys. -/
structure Bucket where
  blockhash : ByteArray
  place : Nat
  keys : Array ByteArray

/-- The snapshot's status cache: the buckets, and a quick test of whether a key may be in one (`mix`). -/
structure Cache where
  buckets : Array Bucket
  seen : Set64

def empty : Cache := ⟨Array.emptyWithCapacity 0, Set64.create 1⟩

/-- A word for the 20 bytes `key` (from `place`) of a transaction of blockhash `blockhash`. Never 0. -/
def mix (blockhash key : ByteArray) (place : Nat) : UInt64 :=
  let golden : UInt64 := 0x9E3779B97F4A7C15
  let seven : UInt64 := 7
  ((Wire.u64 blockhash 0 * golden) ^^^ Wire.u64 key 0 ^^^ (Wire.u64 key 8 >>> seven) ^^^ place.toUInt64) ||| 1

/-- Agave's hash of a transaction's message, `signed` (`VersionedMessage::hash_raw_message`). -/
def messageHash (signed : ByteArray) : ByteArray :=
  Blake3.hash ("solana-tx-message-v1".toUTF8 ++ signed)

/-- Where a `TransactionError` (Agave's `SerdeTransactionError`) at `at_` ends; `none` if it is not one. -/
def errorEnd (file : ByteArray) (at_ : Nat) : Option Nat :=
  if at_ + 4 > file.size then none else
  let tag := Wire.u32 file at_
  let next := at_ + 4
  -- InstructionError(u8, InstructionError)
  if tag == 8 then
    if next + 5 > file.size then none else
    let inner := Wire.u32 file (next + 1)
    let after := next + 5
    -- Custom(u32)
    if inner == 25 then (if after + 4 > file.size then none else some (after + 4))
    -- BorshIoError(String): a length of 8 bytes, then the bytes
    else if inner == 44 then
      if after + 8 > file.size then none else
      let length := Wire.u64 file after
      if length > (file.size - after - 8).toUInt64 then none else some (after + 8 + length.toNat)
    else if inner <= 53 then some after
    else none
  -- DuplicateInstruction(u8), InsufficientFundsForRent { account_index: u8 },
  -- ProgramExecutionTemporarilyRestricted { account_index: u8 }
  else if tag == 30 || tag == 31 || tag == 35 then
    if next + 1 > file.size then none else some (next + 1)
  else if tag <= 38 then some next
  else none

/-- The place of `blockhash` among `buckets`, or `buckets.size`. -/
def bucketOf (buckets : Array Bucket) (blockhash : ByteArray) : Nat := Id.run do
  for h : i in [0:buckets.size] do
    if buckets[i].blockhash == blockhash then
      return i
  return buckets.size

/-- The snapshot's status cache from `status_cache.bin`: what is wrong with the file ("" if nothing), and the cache.
Only slots that are roots count, as Agave's `get_status` finds a key only on a root or an ancestor of the bank,
and a snapshot holds roots only (`StatusCache::root_slot_deltas`). -/
def parse (file : ByteArray) : String × Cache := Id.run do
  let n := file.size.toUInt64
  if n < 8 then
    return (s!"is cut short ({n} bytes)", empty)
  let slots := Wire.u64 file 0
  if slots > n / 17 then
    return (s!"says it holds {slots} slots, more than its {n} bytes can", empty)
  -- (where it is in the file: at most its size, as each step is checked against it first)
  let mut at_ : UInt64 := 8
  let mut buckets : Array Bucket := Array.emptyWithCapacity 512
  let mut count : UInt64 := 0
  for _ in [0:slots.toNat] do
    if at_ + 17 > n then
      return (s!"is cut short in a slot, at byte {at_}", empty)
    let isRoot := Wire.u8 file (at_ + 8).toNat
    if isRoot > 1 then
      return (s!"has a slot whose root flag is {isRoot}, at byte {at_ + 8}", empty)
    let hashes := Wire.u64 file (at_ + 9).toNat
    at_ := at_ + 17
    if hashes > n / 48 then
      return (s!"says a slot holds {hashes} blockhashes, more than its {n} bytes can", empty)
    for _ in [0:hashes.toNat] do
      if at_ + 48 > n then
        return (s!"is cut short in a blockhash's entries, at byte {at_}", empty)
      let blockhash := file.extract at_.toNat (at_ + 32).toNat
      let place := Wire.u64 file (at_ + 32).toNat
      let entries := Wire.u64 file (at_ + 40).toNat
      at_ := at_ + 48
      if entries > n / 24 then
        return (s!"says a blockhash holds {entries} keys, more than its {n} bytes can", empty)
      let mut keys : Array ByteArray := Array.emptyWithCapacity entries.toNat
      for _ in [0:entries.toNat] do
        if at_ + 24 > n then
          return (s!"is cut short in a key, at byte {at_}", empty)
        let key := file.extract at_.toNat (at_ + 20).toNat
        let result := Wire.u32 file (at_ + 20).toNat
        let next := at_ + 24
        if result == 0 then
          at_ := next
        else if result == 1 then
          match errorEnd file next.toNat with
          | none => return (s!"has a transaction's error it cannot read, at byte {next}", empty)
          | some e => at_ := e.toUInt64
        else
          return (s!"has a transaction's result that is neither Ok nor Err ({result}), at byte {at_ + 20}", empty)
        keys := keys.push key
      if isRoot == 1 then
        let b := bucketOf buckets blockhash
        if h : b < buckets.size then
          let old := buckets[b]
          let mut more := old.keys
          for k in keys do
            more := more.push k
          buckets := buckets.set b { old with keys := more } h
        else
          buckets := buckets.push ⟨blockhash, min place.toNat lastPlace, keys⟩
        count := count + keys.size.toUInt64
  if at_ != n then
    return (s!"has {n - at_} bytes after its last slot", empty)
  let mut size : UInt64 := 16
  while size < 2 * count + 16 && size < 0x100000000 do
    size := 2 * size
  let mut seen := Set64.create size.toNat
  for b in buckets do
    for k in b.keys do
      seen := seen.insert (mix b.blockhash k b.place)
  return ("", ⟨buckets, seen⟩)

/-- Whether a transaction of blockhash `blockhash`, its message's hash `hash` (`messageHash`), was processed
before the snapshot, as Agave's `get_status` finds it: under its blockhash, by the 20 bytes from that
blockhash's place. -/
def has (c : Cache) (blockhash hash : ByteArray) : Bool := Id.run do
  if c.buckets.size == 0 then
    return false
  for place in [0:lastPlace + 1] do
    let key := hash.extract place (place + keySize)
    if c.seen.contains (mix blockhash key place) then
      let b := bucketOf c.buckets blockhash
      if h : b < c.buckets.size then
        let bucket := c.buckets[b]
        if bucket.place == place then
          for k in bucket.keys do
            if k == key then
              return true
  return false

/-- How many keys the cache holds, and under how many blockhashes. -/
def size (c : Cache) : UInt64 × Nat := Id.run do
  let mut n : UInt64 := 0
  for b in c.buckets do
    n := n + b.keys.size.toUInt64
  return (n, c.buckets.size)

-- ------------------------------------------------------------------ replay's own, saved with its state

/-- `b` and then blocks `first` to `stop` of `processed` as `save` writes each (its count of words, and the words): a
save done in slices (replay's `Saving`) writes the file a few blocks at a time. -/
def saveBlocks (b0 : ByteArray) (processed : Array (Array UInt64)) (first stop : Nat) : ByteArray := Id.run do
  let mut b := b0
  for h : k in [first:min stop processed.size] do
    have : k < processed.size := Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _)
    let words := processed[k]
    b := Wire.putU64 b words.size.toUInt64
    for w in words do
      b := Wire.putU64 b w
  return b

/-- Replay's status cache (`Chain.processed`: of each of the last 151 blocks, oldest first, two words a
transaction) as `checkpoint` saves it (`processed.bin`): the count of blocks, then of each its count of words and
the words, 8 bytes each. -/
def save (processed : Array (Array UInt64)) : ByteArray :=
  saveBlocks (Wire.putU64 (ByteArray.emptyWithCapacity 1024) processed.size.toUInt64) processed 0 processed.size

/-- Replay's status cache from `processed.bin` (`save`): what is wrong with it ("" if nothing), and the cache. It
holds at most 151 blocks, an even count of words each. -/
def load (file : ByteArray) : String × Array (Array UInt64) := Id.run do
  let n := file.size.toUInt64
  if n < 8 then
    return (s!"is cut short ({n} bytes)", Array.emptyWithCapacity 0)
  let blocks := Wire.u64 file 0
  if blocks > 151 then
    return (s!"holds {blocks} blocks, more than the 151 it may", Array.emptyWithCapacity 0)
  let mut at_ : UInt64 := 8
  let mut out : Array (Array UInt64) := Array.emptyWithCapacity 152
  for _ in [0:blocks.toNat] do
    if at_ + 8 > n then
      return (s!"is cut short, at byte {at_}", Array.emptyWithCapacity 0)
    let words := Wire.u64 file at_.toNat
    at_ := at_ + 8
    if words % 2 != 0 || words > (n - at_) / 8 then
      return (s!"has a block of {words} words at byte {at_ - 8}, which it cannot", Array.emptyWithCapacity 0)
    let mut block : Array UInt64 := Array.emptyWithCapacity words.toNat
    for _ in [0:words.toNat] do
      block := block.push (Wire.u64 file at_.toNat)
      at_ := at_ + 8
    out := out.push block
  if at_ != n then
    return (s!"has {n - at_} bytes after its last block", Array.emptyWithCapacity 0)
  return ("", out)

/-- The slots a snapshot's status cache holds, each with its root flag (0 or 1), in the file's order; what
`parse` reads, walked the same way. Empty if the file is not one (`parse` says why). -/
def slotsIn (file : ByteArray) : Array (UInt64 × UInt64) := Id.run do
  let n := file.size.toUInt64
  if n < 8 then
    return Array.emptyWithCapacity 0
  let slots := Wire.u64 file 0
  if slots > n / 17 then
    return Array.emptyWithCapacity 0
  let mut at_ : UInt64 := 8
  let mut out : Array (UInt64 × UInt64) := Array.emptyWithCapacity slots.toNat
  for _ in [0:slots.toNat] do
    if at_ + 17 > n then
      return Array.emptyWithCapacity 0
    out := out.push (Wire.u64 file at_.toNat, Wire.u8 file (at_ + 8).toNat)
    let hashes := Wire.u64 file (at_ + 9).toNat
    at_ := at_ + 17
    if hashes > n / 48 then
      return Array.emptyWithCapacity 0
    for _ in [0:hashes.toNat] do
      if at_ + 48 > n then
        return Array.emptyWithCapacity 0
      let entries := Wire.u64 file (at_ + 40).toNat
      at_ := at_ + 48
      if entries > n / 24 then
        return Array.emptyWithCapacity 0
      for _ in [0:entries.toNat] do
        if at_ + 24 > n then
          return Array.emptyWithCapacity 0
        let result := Wire.u32 file (at_ + 20).toNat
        let next := at_ + 24
        if result == 0 then
          at_ := next
        else if result == 1 then
          match errorEnd file next.toNat with
          | none => return Array.emptyWithCapacity 0
          | some e => at_ := e.toUInt64
        else
          return Array.emptyWithCapacity 0
  if at_ != n then
    return Array.emptyWithCapacity 0
  return out

end StatusCache
