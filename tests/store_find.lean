import Solana.Accounts
import Crypto.Sha256

/-! `Accounts.Shard.find` gives what `locate` and then `recordAt` give, from one read of the log where they make
three (`RunReplay.World.stored`).

A shard holds accounts of many sizes (no data; a little; a token account's; exactly as long as one read; a vote
account's; ten kilobytes), their addresses in groups of three that share their first eight bytes (what the index
keeps), most written to the log, the last still pending in memory. Every address, and as many that are not there
(some sharing their first eight bytes with ones that are), is looked up both ways: the entry, where the record is,
and the record must be the same. Then the log is cut short in the middle of a record, and again every address
must come out the same both ways, those past the cut unreadable both ways.
(Runs as machine code only: it uses files and system calls.) -/

def base : String := "build/tests/store-find"

/-- Address `i`: the first eight bytes those of its group of three, the rest its own. -/
def address (i : Nat) : ByteArray :=
  (Sha256.hash (s!"group {i / 3}").toUTF8).extract 0 8 ++ (Sha256.hash (s!"account {i}").toUTF8).extract 8 32

/-- An address not there, its first eight bytes those of address `i`'s group. -/
def absentAddress (i : Nat) : ByteArray :=
  (Sha256.hash (s!"group {i / 3}").toUTF8).extract 0 8 ++ (Sha256.hash (s!"not there {i}").toUTF8).extract 8 32

def owner : ByteArray := Sha256.hash "owner".toUTF8

def sizes : Array Nat := #[0, 1, 165, 200, 423, 424, 425, 600, 3762, 10240]

def dataOf (i n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for k in [0:n] do
    b := b.push ((i * 31 + k * 7) % 251).toUInt8
  return b

def recordOf (i : Nat) : ByteArray :=
  let data := dataOf i (sizes[i % sizes.size]!)
  Accounts.recordFrom (address i ++ owner) 0 32 (1000 + i.toUInt64) Accounts.noRent 5 (i % 11 == 0) data 0 data.size

/-- `locate`, then `recordAt` where there is a record and the entry is not 0 (as `World.stored` did). -/
def twoReads (s : Accounts.Shard) (pending key : ByteArray) : IO (UInt64 × UInt64 × ByteArray) := do
  let (entry, loc) ← s.locate pending key 0
  if loc == Accounts.none_ || entry == 0 then
    return (entry, loc, ByteArray.empty)
  return (entry, loc, ← s.recordAt pending loc)

/-- How many of `keys` `find` answers differently from `twoReads` (the record compared where the entry is not
0), and how many were unreadable (entry 0 or no record where there is one). -/
def compare (s : Accounts.Shard) (pending : ByteArray) (keys : Array ByteArray) : IO (Nat × Nat) := do
  let mut wrong := 0
  let mut unreadable := 0
  for key in keys do
    let (e1, l1, r1) ← twoReads s pending key
    let (e2, l2, r2) ← s.find pending key
    if e1 != e2 || l1 != l2 || (e1 != 0 && r1 != r2) then
      wrong := wrong + 1
    if l1 != Accounts.none_ && (e1 == 0 || r1.size == 0) then
      unreadable := unreadable + 1
  return (wrong, unreadable)

def main : IO Unit := do
  Sys.mkdir "build"
  Sys.mkdir "build/tests"
  Sys.mkdir base
  let count := 600
  let dir := s!"{base}/shard"
  Sys.mkdir dir
  let mut shard ← Accounts.Shard.create dir 0 7
  let mut pending := ByteArray.empty
  let mut long := 0
  for i in [0:count] do
    let r := recordOf i
    if r.size > Accounts.Shard.firstRead then
      long := long + 1
    let (entry, loc) ← shard.locate pending r 0
    shard ← shard.point entry (loc == Accounts.none_) (Accounts.Shard.keyOf r 0) (shard.flushed + pending.size.toUInt64)
    pending := pending ++ r
    -- (written every 50; the last 30 stay pending)
    if i % 50 == 49 && i < count - 30 then
      shard ← shard.flush pending
      pending := ByteArray.empty
  let mut keys : Array ByteArray := Array.emptyWithCapacity (2 * count)
  for i in [0:count] do
    keys := keys.push (address i)
    keys := keys.push (absentAddress i)
  let (wrong, unreadable) ← compare shard pending keys
  IO.println s!"find: {keys.size} addresses ({count} there, {pending.size} bytes of them pending, {long} records longer than one read; {count} not there, each sharing its first eight bytes with three that are): {if wrong == 0 then "each the same entry, place and record as locate and recordAt" else s!"{wrong} DIFFERENT"}, {unreadable} unreadable"
  -- the log cut short, in the middle of a record
  let _ ← shard.close pending dir 0
  let s ← Accounts.Shard.openRead dir 0 7
  let size ← Sys.fileSize s.fd
  let w ← Sys.openFile (Accounts.Shard.path dir "accounts" 0) 2
  Sys.truncate w (size * 2 / 3 + 5)
  Sys.close w
  let cut ← Accounts.Shard.openRead dir 0 7
  let (wrongCut, unreadableCut) ← compare cut ByteArray.empty keys
  IO.println s!"a log cut short: {if wrongCut == 0 then "each the same both ways" else s!"{wrongCut} DIFFERENT"}, {if unreadableCut > 0 then "those past the cut unreadable both ways" else "NONE UNREADABLE"}"
