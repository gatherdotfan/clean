import Fast
import Sys
import Solana.Wire

/-!
# The accounts store

Every account of the chain, on disk, findable by address.

The store is a directory of *shards*; an account belongs to the shard its
address selects, so shards never need to talk to one another and each can
be filled by its own process. A shard is two files:

* `accounts-NN.bin`, a log: accounts appended one after another, each an
  88-byte header and its data, the data's runs of zeros written as counts.
  Nothing is rewritten in place; a newer version of an account is appended
  and the old one is simply no longer pointed to.
* `index-NN.bin`, a hash table of 16-byte entries: eight bytes of the
  address, and where in the log the account is. Eight bytes are not the
  whole address, so a lookup confirms the address in the log; entries are
  placed by a hash seeded per store, so nobody can choose addresses that
  pile up in one place.

While a shard is being filled the table lives in memory and is written out
at the end.
-/

namespace Accounts

/-- Bytes at the start of every record in the log: address 32, owner 32,
lamports 8, slot 8, a word holding the data's length (24 bits) and flags
(8 bits), and the length of the data as stored. After them comes the rent
epoch, if the record has one, and then the data. -/
def headerSize : Nat := 88

-- flags: bit 0, the account is executable; bit 1, a rent epoch follows the
-- header (almost every account's is "never", which is not stored); bit 2,
-- the data is stored with its runs of zeros written as counts.

/-- "Not in the store". -/
def none_ : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- The rent epoch of an account that owes no rent, ever: all but a few. -/
def noRent : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- Which of `shards` shards an address belongs to. (The index uses the address's first eight bytes; this uses the next two.) -/
def shardOf (b : ByteArray) (o shards : Nat) : Nat :=
  (Wire.u16 b (o + 8)).toNat % shards

/-- Appends `b[o, o + len)` to `out` with its runs of zeros written as
counts. Account data is mostly zeros (a token account is 165 bytes, more
than half of them zero), so this is most of what makes the store fit a disk.

The coding: a byte below 128 says that many bytes plus one follow as they
are; a byte of 128 or more says that many minus 127 zeros stand here. -/
def packZeros (b : ByteArray) (o len : Nat) (out0 : ByteArray) : ByteArray := Id.run do
  if outside : len > b.size ∨ o > b.size - len then
    return out0
  else
  let stop := o + len
  let mut out := out0
  let mut i := o
  -- bytes from `kept` to `i` are waiting to be written as they are
  let mut kept := o
  repeat
    if h : i < stop then
      if b[i] != 0 then
        i := i + min (Fast.plainRun b i stop) (stop - i)
      else
        let j := i + min (Fast.zeroRun b i stop) (stop - i)
        -- a run of one or two zeros costs less left among its neighbours
        if j - i >= 3 then
          while kept < i do
            let n := if i - kept > 128 then 128 else i - kept
            out := out.push (n - 1).toUInt8
            out := b.copySlice kept out out.size n
            kept := kept + n
          let mut zeros := j - i
          while zeros > 0 do
            let n := if zeros > 128 then 128 else zeros
            out := out.push (127 + n).toUInt8
            zeros := zeros - n
          kept := j
        i := j
    else
      break
  while kept < stop do
    let n := if stop - kept > 128 then 128 else stop - kept
    out := out.push (n - 1).toUInt8
    out := b.copySlice kept out out.size n
    kept := kept + n
  return out

/-- Undoes `packZeros` on `b[o, o + len)`. The result has `size` bytes if the input was well formed (and not otherwise). -/
def zeroRun : ByteArray := Id.run do
  let mut z := ByteArray.emptyWithCapacity 128
  for _ in [0:128] do
    z := z.push 0
  return z

def unpackZeros (b : ByteArray) (o len size : Nat) : ByteArray := Id.run do
  let stop := o + len
  let mut out := ByteArray.emptyWithCapacity (size + 8)
  let mut i := o
  while i < stop do
    if h : i ≥ b.size then
      return ByteArray.empty
    else
    let c := b[i].toNat
    if c < 128 then
      if i + 2 + c > stop || out.size + c + 1 > size then
        return ByteArray.empty
      out := b.copySlice (i + 1) out out.size (c + 1)
      i := i + 2 + c
    else
      if out.size + (c - 127) > size then
        return ByteArray.empty
      out := zeroRun.copySlice 0 out out.size (c - 127)
      i := i + 1
  return out

/-- An account as the log holds it: its address and owner at `pubkey` and `owner` in `keys`, its data at
`data` in `b`. -/
def recordFrom (keys : ByteArray) (pubkey owner : Nat) (lamports rentEpoch slot : UInt64) (executable : Bool)
    (b : ByteArray) (data dataLen : Nat) : ByteArray := Id.run do
  if dataLen > b.size then
    return ByteArray.empty
  -- (room for the counts too: a sixty-fourth more)
  let mut r := ByteArray.emptyWithCapacity ((headerSize + 16 + dataLen) * 65 / 64)
  r := keys.copySlice pubkey r 0 32
  r := keys.copySlice owner r 32 32
  r := Wire.putU64 (Wire.putU64 r lamports) slot
  -- the two words that depend on how the data packs are filled in afterwards
  r := Wire.putU64 r 0
  if rentEpoch != noRent then
    r := Wire.putU64 r rentEpoch
  let body := r.size
  r := packZeros b data dataLen r
  let mut flags := (if executable then 1 else 0) + (if rentEpoch != noRent then 2 else 0) + 4
  if r.size - body >= dataLen then
    -- nothing gained: the data as it is
    r := r.extract 0 body
    r := b.copySlice data r body dataLen
    flags := flags - 4
  let stored := r.size - body
  -- (the header's 88 bytes are there if the keys were)
  if r.size < 88 then
    return r
  -- the data's length (24 bits) and the flags, then the length as stored
  let word := (stored.toUInt64 <<< 32) ||| (flags.toUInt8.toUInt64 <<< 24) ||| (dataLen.toUInt64 &&& 0xFFFFFF)
  return (Wire.putU64 (ByteArray.emptyWithCapacity 8) word).copySlice 0 r 80 8

/-- The same for an account lying in one buffer: `pubkey`, `owner` and `data` are offsets into `b`. -/
def record (b : ByteArray) (pubkey owner : Nat) (lamports rentEpoch slot : UInt64) (executable : Bool) (data dataLen : Nat) : ByteArray :=
  recordFrom b pubkey owner lamports rentEpoch slot executable b data dataLen

def recLamports (r : ByteArray) : UInt64 := Wire.u64 r 64
def recSlot (r : ByteArray) : UInt64 := Wire.u64 r 72
def recDataLen (r : ByteArray) : Nat := (Wire.u32 r 80 &&& 0xFFFFFF).toNat
def recFlags (r : ByteArray) : UInt64 := Wire.u8 r 83
def recExecutable (r : ByteArray) : Bool := recFlags r &&& 1 == 1
/-- Bytes of a record after its 88-byte header: the rent epoch if present, and the data as stored. -/
def recRest (r : ByteArray) : Nat := (if recFlags r &&& 2 != 0 then 8 else 0) + (Wire.u32 r 84).toNat
def recRentEpoch (r : ByteArray) : UInt64 := if recFlags r &&& 2 != 0 then Wire.u64 r headerSize else noRent
/-- The most data an account can have (10 MiB, the chain's limit): the store holds no longer one. -/
def maxData : Nat := 10485760

/-- Whether the lengths in a record's header (`head`, at least `headerSize` bytes) are any the store writes: the data
as stored no longer than the data (`recordFrom` stores it as it is where counting its zeros would not make it
shorter), and the data at most `maxData`; so that what follows the header (`recRest`) is at most `maxData` + 8. A
damaged header can say up to 4 GB, which no read may ask for. -/
def recLengthsHold (head : ByteArray) : Bool :=
  (Wire.u32 head 84).toNat <= recDataLen head && recDataLen head <= maxData

/-- The account's data. Shorter than `recDataLen` only if the record is damaged. -/
def recData (r : ByteArray) : ByteArray :=
  let body := headerSize + (if recFlags r &&& 2 != 0 then 8 else 0)
  let stored := (Wire.u32 r 84).toNat
  if recFlags r &&& 4 != 0 then unpackZeros r body stored (recDataLen r) else r.extract body (body + stored)

structure Shard where
  /-- the index: address of the table, and its size as a power of two -/
  table : UInt64
  bits : Nat
  used : Nat
  seed : UInt64
  /-- the log: its file, and how much of it is on disk -/
  fd : UInt64
  flushed : UInt64
  /-- set when the disk refused a write or memory ran out -/
  failed : Bool
  /-- while the table doubles a part at a time (`gradual`): the table before (0 when none), its size as a power of
  two, and how many of its entries have been put in the new one (`moveSome`); a lookup asks the new one first -/
  old : UInt64
  oldBits : Nat
  moved : UInt64
  /-- whether the table doubles a part at a time (`grow`, `moveSome`), for an index kept in memory alone (the log of
  changes, whose index a restart builds again): where its entries lie then differs from a table doubled at once,
  so an index that is written (`closeTo`) never does -/
  gradual : Bool
  deriving Inhabited

-- While a shard is being filled, the end of its log is still in memory:
-- the functions below that read the log take those `pending` bytes too. The
-- caller owns them (and appends to them in place), which is why they are not
-- a field of the shard.

namespace Shard

def path (dir : String) (kind : String) (id : Nat) : String :=
  s!"{dir}/{kind}-{if id < 10 then "0" else ""}{id}.bin"

/-- Where in a table of `2 ^ bits` entries a key's search starts. -/
@[inline] def home (seed key : UInt64) (bits : Nat) : UInt64 :=
  ((key ^^^ seed) * 0x9E3779B97F4A7C15) >>> (64 - bits).toUInt64

/-- The eight bytes of an address the index keeps (never zero: zero marks an empty entry). -/
@[inline] def keyOf (b : ByteArray) (o : Nat) : UInt64 :=
  let k := Wire.u64 b o
  if k == 0 then 1 else k

/-- A new, empty shard to be filled. -/
def create (dir : String) (id : Nat) (seed : UInt64) : IO Shard := do
  -- (read as well as written: an address seen again is checked against the log)
  let fd ← Sys.openFile (path dir "accounts" id) 0x242
  let bits := 12
  let table ← Sys.mapMemory (16 <<< bits.toUInt64)
  return ⟨table, bits, 0, seed, fd, 0, Sys.isErr fd || table == 0, 0, 0, 0, false⟩

/-- A new, empty shard, as `create`, whose log must be new or empty: one with bytes in it is never emptied, and
the shard is failed instead (a run that goes on from its own saved state keeps its log here: see
`Resume.bankStart`, which says why before this is reached). -/
def createEmpty (dir : String) (id : Nat) (seed : UInt64) : IO Shard := do
  -- (read and written, made if not there, never emptied)
  let fd ← Sys.openFile (path dir "accounts" id) 0x42
  let bits := 12
  let table ← Sys.mapMemory (16 <<< bits.toUInt64)
  let mut bad := Sys.isErr fd || table == 0
  if !bad then
    let (why, used) ← Sys.sizeOfFd fd
    bad := why != 0 || used != 0
  return ⟨table, bits, 0, seed, fd, 0, bad, 0, 0, 0, false⟩

/-- Writes the pending bytes to the log. The caller then starts a new, empty run of pending bytes. -/
def flush (s : Shard) (pending : ByteArray) : IO Shard := do
  if pending.size == 0 then
    return s
  let ok ← Sys.writeFully s.fd pending
  return { s with flushed := s.flushed + pending.size.toUInt64, failed := s.failed || !ok }

/-- `len` bytes of the log at `loc`, whether they are on disk yet or not. -/
def bytesAt (s : Shard) (pending : ByteArray) (loc : UInt64) (len : Nat) : IO ByteArray := do
  if loc >= s.flushed then
    let o := (loc - s.flushed).toNat
    return if o < pending.size then pending.extract o (o + len) else ByteArray.empty
  Sys.readAt s.fd loc len

/-- Whether the record at `loc` whose header is `head` can be read: lengths the store writes (`recLengthsHold`), and
an end within the log (`flushed` bytes on disk, `pending` after them). A record that cannot is not read at all: its
length, from the disk, is not to be trusted with an allocation. -/
def holds (s : Shard) (pending : ByteArray) (loc : UInt64) (head : ByteArray) : Bool :=
  let size := s.flushed + pending.size.toUInt64
  recLengthsHold head && loc <= size && (headerSize + recRest head).toUInt64 <= size - loc

/-- The whole record at `loc`; empty if the log cannot be read, or the record is not one the store writes or does not
fit in the log (`holds`; `fault` says why). -/
def recordAt (s : Shard) (pending : ByteArray) (loc : UInt64) : IO ByteArray := do
  let head ← s.bytesAt pending loc headerSize
  if head.size < headerSize || !(s.holds pending loc head) then
    return ByteArray.empty
  let rest := recRest head
  if rest == 0 then
    return head
  let tail ← s.bytesAt pending (loc + headerSize.toUInt64) rest
  if tail.size != rest then
    return ByteArray.empty
  return head ++ tail

/-- `locate` in one table (`table`, of `2 ^ bits` entries). -/
def locateIn (s : Shard) (table : UInt64) (bits : Nat) (pending : ByteArray) (b : ByteArray) (o : Nat) :
    IO (UInt64 × UInt64) := do
  let key := keyOf b o
  let mask := ((1 : UInt64) <<< bits.toUInt64) - 1
  let mut i := home s.seed key bits
  repeat
    let entry := table + 16 * i
    let k ← Mem.load64 entry
    if k == 0 then
      return (entry, none_)
    if k == key then
      -- the same eight bytes: the log says whether it is the same address
      let loc ← Mem.load64 (entry + 8)
      let head ← s.bytesAt pending loc 32
      if head.size != 32 then
        return (0, loc)
      if Wire.eqAt head 0 b o 32 then
        return (entry, loc)
    i := (i + 1) &&& mask
  return (0, none_)

/-- Looks an address up. Returns the address of its index entry (or of the
empty entry where it would go) and where its record is (`none_` if it has
none). An entry address of 0 means the log could not be read: neither that
the address is there nor that it is not. The second word is then where the
record is that could not be read (`fault` says why). While the table grows a
part at a time, an address not in the new table may be in the old one (not
moved yet): its entry there is the one to change; one in neither goes in the
new table. -/
def locate (s : Shard) (pending : ByteArray) (b : ByteArray) (o : Nat) : IO (UInt64 × UInt64) := do
  let (entry, loc) ← s.locateIn s.table s.bits pending b o
  if s.old == 0 || entry == 0 || loc != none_ then
    return (entry, loc)
  let (before, at_) ← s.locateIn s.old s.oldBits pending b o
  if before == 0 || at_ != none_ then
    return (before, at_)
  return (entry, none_)

/-- Bytes `find` reads at once where the index points: the address, the header and the data of most accounts
(a token account's record is 253 bytes, a stake account's 288). -/
def firstRead : Nat := 512

/-- `find` in one table (`table`, of `2 ^ bits` entries). -/
def findIn (s : Shard) (table : UInt64) (bits : Nat) (pending : ByteArray) (key : ByteArray) :
    IO (UInt64 × UInt64 × ByteArray) := do
  let k := keyOf key 0
  let mask := ((1 : UInt64) <<< bits.toUInt64) - 1
  let mut i := home s.seed k bits
  repeat
    let entry := table + 16 * i
    let e ← Mem.load64 entry
    if e == 0 then
      return (entry, none_, ByteArray.empty)
    if e == k then
      -- the same eight bytes: the log says whether it is the same address, and holds the record
      let loc ← Mem.load64 (entry + 8)
      let first ← s.bytesAt pending loc firstRead
      if first.size < 32 then
        return (0, loc, ByteArray.empty)
      if Wire.eqAt first 0 key 0 32 then
        if first.size < headerSize || !(s.holds pending loc first) then
          return (entry, loc, ByteArray.empty)
        let rest := recRest first
        if headerSize + rest <= first.size then
          return (entry, loc, if headerSize + rest == first.size then first else first.extract 0 (headerSize + rest))
        let more := headerSize + rest - first.size
        let tail ← s.bytesAt pending (loc + first.size.toUInt64) more
        if tail.size != more then
          return (entry, loc, ByteArray.empty)
        return (entry, loc, first ++ tail)
    i := (i + 1) &&& mask
  return (0, none_, ByteArray.empty)

/-- `locate` and then `recordAt`, for a read: where the index entry is, where the record is, and the record
(empty if there is none, or it cannot be read). The same three answers as the two, from one read of the log
(`firstRead` bytes) where they make three (the address, the header, the rest); a second only for a record
longer than that. While the table grows a part at a time, the old table is asked for what the new one has not. -/
def find (s : Shard) (pending : ByteArray) (key : ByteArray) : IO (UInt64 × UInt64 × ByteArray) := do
  let (entry, loc, r) ← s.findIn s.table s.bits pending key
  if s.old == 0 || entry == 0 || loc != none_ then
    return (entry, loc, r)
  let (before, at_, r2) ← s.findIn s.old s.oldBits pending key
  if before == 0 || at_ != none_ then
    return (before, at_, r2)
  return (entry, none_, ByteArray.empty)

/-- Where the index (`table`, of `2 ^ bits` entries) has a record for the eight bytes of `key` it keeps, or `none_`:
the log is not read to tell whether it is that address (another with the same eight bytes would give its record).
For a hint alone (`adviseRecord`), never for a read. -/
def guessIn (s : Shard) (table : UInt64) (bits : Nat) (key : ByteArray) : IO UInt64 := do
  if table == 0 then
    return none_
  let k := keyOf key 0
  let mask := ((1 : UInt64) <<< bits.toUInt64) - 1
  let mut i := home s.seed k bits
  repeat
    let entry := table + 16 * i
    let e ← Mem.load64 entry
    if e == 0 then
      return none_
    if e == k then
      return (← Mem.load64 (entry + 8))
    i := (i + 1) &&& mask
  return none_

/-- `guessIn` the table, and the old one while the table grows a part at a time. -/
def guess (s : Shard) (key : ByteArray) : IO UInt64 := do
  let loc ← s.guessIn s.table s.bits key
  if loc != none_ || s.old == 0 then
    return loc
  s.guessIn s.old s.oldBits key

/-- Asks for the page of the index where the search for `key` starts to be read from its file, without waiting
(`Sys.adviseMapped`): for an index mapped from a file (`openReadFrom`). A hint alone. -/
def adviseIndex (s : Shard) (key : ByteArray) : IO Unit := do
  if s.table != 0 then
    let entry := s.table + 16 * home s.seed (keyOf key 0) s.bits
    Sys.adviseMapped (entry &&& ~~~(4095 : UInt64)) 4096

/-- Asks for the first `firstRead` bytes of the record at `loc` (`find` reads those first) to be read from the log,
without waiting (`Sys.adviseRead`); nothing not on disk yet (past `flushed`). A hint alone. -/
def adviseRecord (s : Shard) (loc : UInt64) : IO Unit := do
  if loc < s.flushed then
    Sys.adviseRead s.fd loc firstRead.toUInt64

/-- Why the record at `loc`, where the index points, cannot be read (`locate` gave an entry of 0, or `recordAt`
an empty record), for a message: the log's file, and where reading the record stops and how. Only for that:
it reads the record again. -/
def fault (s : Shard) (pending : ByteArray) (loc : UInt64) : IO String := do
  let head ← s.bytesAt pending loc headerSize
  if head.size == headerSize && !(recLengthsHold head) then
    return s!"{← Sys.fdPath s.fd}: the record at offset {loc} that its index points to cannot be read (its header says {recDataLen head} bytes of data, {Wire.u32 head 84} of them stored: no record the store writes says that)"
  if head.size == headerSize && !(s.holds pending loc head) then
    return s!"{← Sys.fdPath s.fd}: the record at offset {loc} that its index points to cannot be read (its header says it is {headerSize + recRest head} bytes long, which runs past the log's end at {s.flushed + pending.size.toUInt64})"
  let tail ← if head.size == headerSize then s.bytesAt pending (loc + headerSize.toUInt64) (recRest head) else pure ByteArray.empty
  let stop := loc + head.size.toUInt64 + tail.size.toUInt64
  let whole := head.size == headerSize && tail.size == recRest head
  let r ← if whole || stop >= s.flushed then pure (0 : UInt64) else Sys.readFault s.fd stop
  let how :=
    if whole then "it reads whole now: a read of it had failed"
    else if stop >= s.flushed then s!"the log has only {s.flushed + pending.size.toUInt64} bytes"
    else if r == 0 then s!"the file ends at offset {stop}"
    else if Sys.isErr r then s!"a read at offset {stop} fails with error {Sys.errno r}"
    else s!"a read at offset {stop} had failed"
  return s!"{← Sys.fdPath s.fd}: the record at offset {loc} that its index points to cannot be read ({how})"

/-- Puts the entries of the old table from `moved` on into the new one, at most `most` of them (the old table's
size in all), each where the new table's search for it finds it; with all in, the old table goes. -/
def moveSome (s : Shard) (most : UInt64) : IO Shard := do
  if s.old == 0 then
    return s
  let size := (1 : UInt64) <<< s.oldBits.toUInt64
  let stop := if most >= size - s.moved then size else s.moved + most
  let mask := ((1 : UInt64) <<< s.bits.toUInt64) - 1
  let mut i := s.moved
  while i < stop do
    let entry := s.old + 16 * i
    let k ← Mem.load64 entry
    if k != 0 then
      -- (an address is in one table or the other, never both: it goes to the first free entry from its home)
      let mut j := home s.seed k s.bits
      let mut taken ← Mem.load64 (s.table + 16 * j)
      while taken != 0 do
        j := (j + 1) &&& mask
        taken ← Mem.load64 (s.table + 16 * j)
      Mem.store64 (s.table + 16 * j) k
      Mem.store64 (s.table + 16 * j + 8) (← Mem.load64 (entry + 8))
    i := i + 1
  if i < size then
    return { s with moved := i }
  Sys.unmap s.old (16 <<< s.oldBits.toUInt64)
  return { s with old := 0, oldBits := 0, moved := 0 }

/-- Every entry of the old table in the new one (`moveSome`). -/
def moveAll (s : Shard) : IO Shard := s.moveSome 0xFFFFFFFFFFFFFFFF

/-- Doubles the table (one of 2^48 entries would not fit in memory): at once, or, `gradual`, by taking a new
table for what comes, the old one kept to be moved into it a part at a time (`moveSome`) and asked meanwhile. -/
def grow (s0 : Shard) : IO Shard := do
  -- (a table that doubles a part at a time has all of the doubling before in it first)
  let s ← s0.moveAll
  if s.bits >= 48 then
    return { s with failed := true }
  let bits := s.bits + 1
  let table ← Sys.mapMemory (16 <<< bits.toUInt64)
  if table == 0 then
    return { s with failed := true }
  if s.gradual then
    return { s with table := table, bits := bits, old := s.table, oldBits := s.bits, moved := 0 }
  let mask := ((1 : UInt64) <<< bits.toUInt64) - 1
  let old := (16 : UInt64) <<< s.bits.toUInt64
  let mut entry := s.table
  while entry < s.table + old do
    let k ← Mem.load64 entry
    if k != 0 then
      let mut j := home s.seed k bits
      let mut taken ← Mem.load64 (table + 16 * j)
      while taken != 0 do
        j := (j + 1) &&& mask
        taken ← Mem.load64 (table + 16 * j)
      Mem.store64 (table + 16 * j) k
      Mem.store64 (table + 16 * j + 8) (← Mem.load64 (entry + 8))
    entry := entry + 16
  Sys.unmap s.table old
  return { s with table := table, bits := bits }

/-- Points an index entry at the record at `loc` of the log. `entry` must
come from `locate` for that record's address (whose first eight bytes are
`key`), with no change to the index in between; `fresh` says the address
had no entry. -/
def point (s : Shard) (entry : UInt64) (fresh : Bool) (key loc : UInt64) : IO Shard := do
  Mem.store64 (entry + 8) loc
  if !fresh then
    return s
  Mem.store64 entry key
  -- (counted in 64 bits: there is not memory for a table that full)
  let used := s.used.toUInt64 + 1
  let next := { s with used := used.toNat }
  -- keep the table at most five eighths full
  if used * 8 > (5 : UInt64) <<< s.bits.toUInt64 then
    return ← next.grow
  return next

/-- Finishes filling: writes the rest of the log, and the index to `indexPath`, and waits until both are on
the disk (failed if either write or either sync fails: a store marked loaded must survive the machine
stopping right after). -/
def closeTo (s0 : Shard) (pending : ByteArray) (indexPath : String) : IO Shard := do
  -- (an index that is written has doubled at once; were it not, the table it writes is whole first)
  let s ← s0.moveAll
  let done ← s.flush pending
  let logSynced ← Sys.sync done.fd
  Sys.close done.fd
  let fd ← Sys.openFile indexPath 0x241
  let ok ← Sys.writeFrom fd s.table (16 <<< s.bits.toUInt64)
  let indexSynced ← if Sys.isErr fd then pure false else Sys.sync fd
  Sys.close fd
  return { done with failed := done.failed || !logSynced || Sys.isErr fd || !ok || !indexSynced }

/-- Finishes filling: writes the rest of the log, and the index. -/
def close (s : Shard) (pending : ByteArray) (dir : String) (id : Nat) : IO Shard :=
  s.closeTo pending (path dir "index" id)

/-- Opens a filled shard to be filled further: new records go after the log's end, and the index, its
table read from `index-NN.bin` into memory, is written out by `closeTo` (to another file, so that the old
index stays as it was until the new one is known to be good). Nothing on disk changes but the log, which
only grows: cut back to its old length, the shard is again what it was. -/
def openUpdate (dir : String) (id : Nat) (seed : UInt64) : IO Shard := do
  -- (read, and written at its end)
  let fd ← Sys.openFile (path dir "accounts" id) 0x402
  let ifd ← Sys.openFile (path dir "index" id) 0
  if Sys.isErr fd || Sys.isErr ifd then
    if !(Sys.isErr ifd) then
      Sys.close ifd
    return ⟨0, 0, 0, seed, fd, 0, true, 0, 0, 0, false⟩
  let size ← Sys.fileSize ifd
  let mut bits := 0
  while bits < 48 && (16 : UInt64) <<< bits.toUInt64 < size do
    bits := bits + 1
  -- (a private copy of the file: the table grows and changes in memory alone)
  let table : UInt64 ← if size == 0 then pure 0 else Sys.mapPrivate ifd size
  Sys.close ifd
  let length ← Sys.fileSize fd
  if table == 0 || (16 : UInt64) <<< bits.toUInt64 != size then
    return ⟨table, bits, 0, seed, fd, length, true, 0, 0, 0, false⟩
  -- how full the table is, for when it has to grow
  -- (counted in 64 bits, as `point` counts)
  let mut used : UInt64 := 0
  let mut entry := table
  while entry < table + size do
    if (← Mem.load64 entry) != 0 then
      used := used + 1
    entry := entry + 16
  return ⟨table, bits, used.toNat, seed, fd, length, false, 0, 0, 0, false⟩

/-- Opens a log that an earlier run was filling: its first `length` bytes are indexed again. With
`filling`, to go on filling it: what lies after them (a write that was never finished) is cut off, and a log that
cannot be cut is failed. It is written at its end (O_APPEND): left uncut, the next records would go after that
unfinished write while the index points where the log was cut, to its bytes, and a restart would read them as
records. -/
def reopen (dir : String) (id : Nat) (seed length : UInt64) (filling : Bool) : IO Shard := do
  -- (read; or read, written, and written at its end)
  let fd ← Sys.openFile (path dir "accounts" id) (if filling then 0x402 else 0)
  let table ← Sys.mapMemory 65536
  let mut s : Shard :=
    ⟨table, 12, 0, seed, fd, length, Sys.isErr fd || table == 0 || (← Sys.fileSize fd) < length, 0, 0, 0, false⟩
  if !s.failed && filling && !(← Sys.cutTo fd length) then
    s := { s with failed := true }
  let mut loc : UInt64 := 0
  while loc < length && !s.failed do
    let head ← Sys.readAt fd loc headerSize
    -- (a header whose lengths the store does not write, or whose record runs past `length`, is damage: what follows
    -- it cannot be found)
    let whole := head.size == headerSize && recLengthsHold head && (headerSize + recRest head).toUInt64 <= length - loc
    let (entry, found) ← if whole then s.locate ByteArray.empty head 0 else pure (0, none_)
    if entry == 0 then
      s := { s with failed := true }
    else
      s ← s.point entry (found == none_) (keyOf head 0) loc
      loc := loc + (headerSize + recRest head).toUInt64
  return s

/-- Opens shard `id` to be read, with the index at `indexPath` (an update writes its new one beside the old,
until the update is known to be good). -/
def openReadFrom (dir : String) (id : Nat) (seed : UInt64) (indexPath : String) : IO Shard := do
  let fd ← Sys.openFile (path dir "accounts" id) 0
  let ifd ← Sys.openFile indexPath 0
  if Sys.isErr fd || Sys.isErr ifd then
    return ⟨0, 0, 0, seed, 0, 0, true, 0, 0, 0, false⟩
  let size ← Sys.fileSize ifd
  let table ← Sys.mapFile ifd size
  Sys.close ifd
  let mut bits := 0
  while bits < 60 && (16 : UInt64) <<< bits.toUInt64 < size do
    bits := bits + 1
  let length ← Sys.fileSize fd
  return ⟨table, bits, 0, seed, fd, length, table == 0 || (16 : UInt64) <<< bits.toUInt64 != size, 0, 0, 0, false⟩

/-- Opens a filled shard for reading (there are no pending bytes then). -/
def openRead (dir : String) (id : Nat) (seed : UInt64) : IO Shard :=
  openReadFrom dir id seed (path dir "index" id)

/-- Lets go of a shard opened to be read (`openRead`, `openReadFrom`): its index's mapping and its log's file. -/
def release (s : Shard) : IO Unit := do
  if s.table != 0 then
    Sys.unmap s.table ((16 : UInt64) <<< s.bits.toUInt64)
  if s.old != 0 then
    Sys.unmap s.old ((16 : UInt64) <<< s.oldBits.toUInt64)
  if !(Sys.isErr s.fd) && s.fd != 0 then
    Sys.close s.fd

end Shard

end Accounts
