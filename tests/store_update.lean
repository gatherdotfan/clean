import Solana.Accounts
import Crypto.Sha256

/-! A filled shard updated in place, as an incremental snapshot updates a store (`Shard.openUpdate`):
newer versions and new accounts appended to the log, the new index written beside the old one. Until
the new index takes the old one's place, the shard cut back to its old length is the shard as it was;
afterwards every account is found in its newest version, the new ones too. (Runs as machine code only:
it uses files.) -/

def dir : String := "build/tests/store-update-tmp"
def seed : UInt64 := 0x0FEDCBA987654321

def address (i : Nat) : ByteArray := Id.run do
  let h := Sha256.hash (s!"account {i}").toUTF8
  if i % 4 != 3 then
    return h
  -- every fourth one shares its first eight bytes with the one before
  let before := Sha256.hash (s!"account {i - 1}").toUTF8
  return before.extract 0 8 ++ h.extract 8 32

def dataOf (i version : Nat) : ByteArray := Id.run do
  let n := (i * 37 + version * 11) % 500
  let mut b := ByteArray.emptyWithCapacity n
  for k in [0:n] do
    b := b.push (if (k / (i % 13 + 1)) % 3 == 0 then (i + k + version).toUInt8 else 0)
  return b

def recordOf (i version : Nat) : ByteArray :=
  let data := dataOf i version
  Accounts.record (address i ++ Sha256.hash "owner".toUTF8 ++ data) 0 32 (1000 + i.toUInt64 + version.toUInt64)
    0xFFFFFFFFFFFFFFFF (5 + version.toUInt64) (i % 9 == 0) 64 data.size

/-- Files `recordOf i version` for each `i` in `which`, newest wins as the snapshot workers do. -/
def fill (s0 : Accounts.Shard) (which : Array Nat) (version : Nat) : IO Accounts.Shard := do
  let mut shard := s0
  let mut pending := ByteArray.emptyWithCapacity 300000
  for i in which do
    let r := recordOf i version
    let (entry, loc) ← shard.locate pending r 0
    if entry == 0 then
      return { shard with failed := true }
    shard ← shard.point entry (loc == Accounts.none_) (Accounts.Shard.keyOf r 0) (shard.flushed + pending.size.toUInt64)
    pending := pending ++ r
    if pending.size >= 262144 then
      shard ← shard.flush pending
      pending := ByteArray.emptyWithCapacity 300000
  shard ← shard.closeTo pending (s!"{dir}/index-03.new")
  return shard

/-- How many of `which` the shard finds as `recordOf i version`, byte for byte, where `version` is 1 for
every third account if `thirds` and for all if `all`, and 0 otherwise. -/
def check (store : Accounts.Shard) (which : Array Nat) (thirds all : Bool) : IO Nat := do
  let mut right := 0
  for i in which do
    let (_, loc) ← store.locate ByteArray.empty (address i) 0
    if loc != Accounts.none_ then
      let r ← store.recordAt ByteArray.empty loc
      let version := if all || (thirds && i % 3 == 0) then 1 else 0
      if r == recordOf i version then
        right := right + 1
  return right

def absent (store : Accounts.Shard) (which : Array Nat) : IO Nat := do
  let mut n := 0
  for i in which do
    let (_, loc) ← store.locate ByteArray.empty (address i) 0
    if loc == Accounts.none_ then
      n := n + 1
  return n

def main : IO Unit := do
  Sys.mkdir "build"
  Sys.mkdir "build/tests"
  Sys.mkdir dir
  let mut first : Array Nat := #[]
  let mut changed : Array Nat := #[]
  let mut added : Array Nat := #[]
  let mut never : Array Nat := #[]
  for i in [0:6000] do
    first := first.push i
    if i % 3 == 0 then
      changed := changed.push i
  for i in [6000:15000] do
    added := added.push i
  -- (what the update files: the changed ones, then the new ones)
  let mut update := changed
  for i in added do
    update := update.push i
  for i in [20000:22000] do
    never := never.push i
  -- the store as a full snapshot left it
  let mut shard ← Accounts.Shard.create dir 3 seed
  shard ← fill shard first 0
  let _ ← Sys.rename s!"{dir}/index-03.new" (Accounts.Shard.path dir "index" 3)
  IO.println s!"filled: failed {shard.failed}, {shard.used} accounts in a table of {1 <<< shard.bits}"
  let length ← Sys.sizeOrWhy (Accounts.Shard.path dir "accounts" 3)
  let oldIndex ← IO.FS.readBinFile (Accounts.Shard.path dir "index" 3)

  -- an update: every third account in a newer version, and accounts that were not there
  let opened ← Accounts.Shard.openUpdate dir 3 seed
  IO.println s!"opened to update: failed {opened.failed}, {opened.used} accounts in a table of {1 <<< opened.bits}, log of {opened.flushed} bytes (on disk {length.2})"
  shard ← fill opened update 1
  IO.println s!"updated: failed {shard.failed}, {shard.used} accounts in a table of {1 <<< shard.bits}"
  IO.println s!"the old index is untouched: {(← IO.FS.readBinFile (Accounts.Shard.path dir "index" 3)) == oldIndex}"
  let grown ← Sys.sizeOrWhy (Accounts.Shard.path dir "accounts" 3)
  IO.println s!"the log grew: {grown.2 > length.2}"

  -- put back: the log cut to its old length, the old index as it was
  let fd ← Sys.openFile (Accounts.Shard.path dir "accounts" 3) 2
  Sys.truncate fd length.2
  Sys.close fd
  let back ← Accounts.Shard.openRead dir 3 seed
  IO.println s!"put back: failed {back.failed}; {← check back first false false} of {first.size} found as they were, {← absent back added} of {added.size} new ones absent"

  -- again, and this time the new index takes the old one's place
  shard ← fill (← Accounts.Shard.openUpdate dir 3 seed) update 1
  let moved ← Sys.rename s!"{dir}/index-03.new" (Accounts.Shard.path dir "index" 3)
  let store ← Accounts.Shard.openRead dir 3 seed
  IO.println s!"updated again and moved into place ({moved}): failed {store.failed}, table of {1 <<< store.bits}"
  IO.println s!"found {← check store first true false} of {first.size} in their newest version, {← check store added false true} of {added.size} new ones"
  IO.println s!"never filed: {← absent store never} of 2000 not found"
  -- a shard that is not there, or whose index is damaged, cannot be updated
  IO.println s!"a shard that is not there: failed {(← Accounts.Shard.openUpdate dir 4 seed).failed}"
  let _ ← Sys.writeFileAtomic (Accounts.Shard.path dir "index" 5) (((ByteArray.emptyWithCapacity 3).push 1).push 2 |>.push 3)
  let _ ← Sys.writeFileAtomic (Accounts.Shard.path dir "accounts" 5) ByteArray.empty
  IO.println s!"an index of 3 bytes: failed {(← Accounts.Shard.openUpdate dir 5 seed).failed}"
