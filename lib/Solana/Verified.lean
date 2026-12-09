import Solana.Bank
import Crypto.XXHash
import Sys

/-!
# Programs known to pass the verifier (`leansol replay --verified-record`)

Each worker reads and verifies the code of every program it is sent (`Bank.withPrograms`, `Sbpf.Program.verified`):
after a restart all of them again, in each worker, and again whenever one it forgot is sent again. The verifier
(`Sbpf.verifyCode`) asks only the code; and a program's code is one for each version of it, as the workers'
code is told apart by (`Parallel.versionOf`): its address, the slot after it was deployed, the size of the account
holding its code. (The upgradeable loader refuses to upgrade, close or extend a program in the slot it was
deployed in, "Program was deployed in this block already", so a slot holds one deployment of it; the older
loaders' programs never change.)

So a version that passed once passes again: `Record` holds the versions that passed (`idOf`), and
`Bank.withProgramsRecorded` registers one of them without verifying it again. A record is kept in a file
(`STATE/replay/verified.bin`), which outlives the run: a header (`magic`, then `rules`), then for each version
its 48 bytes and 8 of a check (`entry`). A worker appends each version that passed, and reads the file when it
starts. What does not read as a record (another header, a check that fails: a file cut short, the rules
changed) ends what is taken from it: a version not in it is verified, as without the record.

Only versions that passed are recorded: one that does not is verified each time, and refused each time.
-/

namespace Verified

/-- The rules `Sbpf.verifyCode` checks, as a number: to be changed with them, so that a record made under other
rules is not taken (read as empty, and started again). -/
def rules : UInt64 := 1

def magic : ByteArray := "LSVERIF1".toUTF8

/-- The file's first 16 bytes. -/
def header : ByteArray := Wire.putU64 magic rules

/-- What a version is known by: the program's address, the slot from which it can be called (the one after it
was deployed: `Sbpf.Program.since`), and the size of the account holding its code; 48 bytes. -/
def idOf (key : ByteArray) (since : UInt64) (holderSize : Nat) : ByteArray :=
  Wire.putU64 (Wire.putU64 (ByteArray.emptyWithCapacity 48 ++ key) since) holderSize.toUInt64

/-- A version as the file holds it: its 48 bytes and a check of them (under `rules`). -/
def entry (id : ByteArray) : ByteArray := Wire.putU64 id (XXHash.hash64 (Wire.putU64 id rules))

/-- The versions that passed: `ids`, and where each is (its number + 1, 0: none), open-addressed by eight bytes of
the address and the slot, in `table` (a power of two in size, at most half full). -/
structure Record where
  table : Array Nat
  ids : Array ByteArray

def Record.empty : Record := ⟨Array.replicate 1024 0, Array.emptyWithCapacity 512⟩

def placeOf (id : ByteArray) (size : Nat) : UInt64 :=
  (Wire.u64 id 0 ^^^ (Wire.u64 id 32 * 0x9E3779B97F4A7C15)) &&& (size.toUInt64 - 1)

/-- Whether `id` is recorded. -/
def Record.has (r : Record) (id : ByteArray) : Bool := Id.run do
  let size := r.table.size
  let mask := size.toUInt64 - 1
  let mut at_ := placeOf id size
  for _ in [0:size] do
    if h : at_.toNat < size then
      let n := r.table[at_.toNat]
      if n == 0 then
        return false
      if h2 : n - 1 < r.ids.size then
        if r.ids[n - 1] == id then
          return true
    at_ := (at_ + 1) &&& mask
  return false

/-- `table` with `ids`' `k`th put where it goes. -/
def put (table : Array Nat) (id : ByteArray) (k : Nat) : Array Nat := Id.run do
  let size := table.size
  let mask := size.toUInt64 - 1
  let mut out := table
  let mut at_ := placeOf id size
  for _ in [0:size] do
    if h : at_.toNat < out.size then
      if out[at_.toNat] == 0 then
        return out.set at_.toNat (k + 1)
    at_ := (at_ + 1) &&& mask
  return out

/-- `r` with `id` recorded (as it was if it is already). -/
def Record.add (r : Record) (id : ByteArray) : Record := Id.run do
  if r.has id then
    return r
  let ids := r.ids.push id
  if 2 * ids.size < r.table.size then
    return ⟨put r.table id (ids.size - 1), ids⟩
  -- (twice the room, every version put again)
  let mut table : Array Nat := Array.replicate (2 * r.table.size) 0
  for hk : k in [0:ids.size] do
    table := put table ids[k] k
  return ⟨table, ids⟩

/-- The record a file holds (`entry` after `entry`, after `header`): what reads as one, up to the first that does
not; none if the header is not this one's. -/
def ofBytes (b : ByteArray) : Record := Id.run do
  let mut r := Record.empty
  if b.size < 16 || b.extract 0 16 != header then
    return r
  let mut o : UInt64 := 16
  while o + 56 <= b.size.toUInt64 do
    let id := b.extract o.toNat (o + 48).toNat
    if XXHash.hash64 (Wire.putU64 id rules) != Wire.u64 b (o + 48).toNat then
      return r
    r := r.add id
    o := o + 56
  return r

/-- The record in the file at `path` (empty if there is none, or it is another's). -/
def load (path : String) : IO Record := do
  let (why, b) ← Sys.readFileOrWhy path 0x10000000
  return if why != 0 then Record.empty else ofBytes b

/-- Makes the file at `path` one a record can be appended to: left as it is if it starts with `header`, else
(none, another's) made anew, with nothing recorded. False if it cannot be written. -/
def prepare (path : String) : IO Bool := do
  let (why, b) ← Sys.readFileOrWhy path 0x10000000
  if why == 0 && b.size >= 16 && b.extract 0 16 == header then
    return true
  Sys.writeFileAtomic path header

end Verified

namespace Bank

/-- `Bank.withPrograms`, but a version `record` holds is not verified again (`Verified`): the bank, and the
versions that were verified here and passed, to be recorded. -/
def Bank.withProgramsRecorded (bank : Bank) (keys : Array ByteArray) (all : Bool) (record : Verified.Record)
    : Bank × Array ByteArray := Id.run do
  let v1 := Wire.u64 loaderV1 0
  let v2 := Wire.u64 loaderV2 0
  let v3 := Wire.u64 Sbpf.loaderId 0
  let mut owned : UInt64 := 0
  for a in bank.accounts do
    let head := Wire.u64 a.owner 0
    if head == v1 || head == v2 || head == v3 then
      owned := owned ||| ((1 : UInt64) <<< (Wire.u64 a.key 0 &&& 63))
  let mut out := bank
  let mut passed : Array ByteArray := Array.emptyWithCapacity 0
  for key in keys do
    let at_ := if (owned >>> (Wire.u64 key 0 &&& 63)) &&& 1 == 0 then Sbpf.notFound else find out.accounts key
    if h : at_ < out.accounts.size then
      let account := out.accounts[at_]
      if (account.owner == loaderV2 || account.owner == loaderV1) && account.executable && (all || !(hasProgram out key)) then
        let id := Verified.idOf key 0 account.data.size
        let parsed := Sbpf.parse account.data
        let known := parsed.error == "" && record.has id
        let program := if known then parsed else parsed.verified
        if !known && program.error == "" then
          passed := passed.push id
        out := { out with machine := out.machine.add key { program with since := (if program.error != "" then 0xFFFFFFFFFFFFFFFF else 0), packed := account.owner == loaderV1 } }
      else if account.owner == Sbpf.loaderId && Sbpf.loaderKind account == 2
          && (!(hasProgram out key) || (all && (find out.accounts (account.data.extract 4 36) != Sbpf.notFound
            || named keys (account.data.extract 4 36)))) then
        let holder := find out.accounts (account.data.extract 4 36)
        let code := if h : holder < out.accounts.size then out.accounts[holder].data else ByteArray.empty
        if code.size > 45 && Wire.u32 code 0 == 3 then
          let since := Wire.u64 code 4 + 1
          let id := Verified.idOf key since code.size
          let parsed := Sbpf.parse (code.extract 45 code.size)
          let known := parsed.error == "" && record.has id
          let program := if known then parsed else parsed.verified
          if program.error != "" then
            out := { out with machine := out.machine.add key { program with since := 0xFFFFFFFFFFFFFFFF, holderSize := code.size } }
          else
            if !known then
              passed := passed.push id
            out := { out with machine := out.machine.add key { program with since := since, holderSize := code.size } }
        else
          let program := Sbpf.Program.failed ByteArray.empty "the program was closed"
          out := { out with machine := out.machine.add key { program with since := 0xFFFFFFFFFFFFFFFF, holderSize := code.size } }
  return (out, passed)

end Bank
