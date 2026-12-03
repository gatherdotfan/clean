import Solana.Sbpf
import Encoding.Hex

/-! The hash system calls (here `sol_sha256`) pay for each range before taking its bytes, as Agave does,
so the work stops where the budget does: a range the budget cannot pay for ends the program with the
budget spent, and the ranges after it are not looked at (one that could not be read is then never
found). Within the budget the hash is as before. Small programs, assembled here, write the ranges'
list on the heap, make the call, and copy the hash into an account. -/

def wrap (code : ByteArray) : ByteArray := Id.run do
  let names := Hex.decode "002e74657874002e736873747274616200"   -- "", ".text", ".shstrtab"
  let table := 64 + code.size + 24
  let mut f := Sbpf.zeros ByteArray.empty (table + 192)
  f := (Hex.decode "7f454c46020101").copySlice 0 f 0 7
  f := Sbpf.storeAt f 16 2 3
  f := Sbpf.storeAt f 18 2 247
  f := Sbpf.storeAt f 20 4 1            -- the ELF version (Agave's parser checks it)
  f := Sbpf.storeAt f 24 8 64
  f := Sbpf.storeAt f 40 8 table.toUInt64
  f := Sbpf.storeAt f 52 2 64           -- the sizes of the header and of program and section headers
  f := Sbpf.storeAt f 54 2 56
  f := Sbpf.storeAt f 58 2 64
  f := Sbpf.storeAt f 60 2 3
  f := Sbpf.storeAt f 62 2 2
  f := code.copySlice 0 f 64 code.size
  f := names.copySlice 0 f (64 + code.size) names.size
  f := Sbpf.storeAt f (table + 64) 4 1
  f := Sbpf.storeAt f (table + 64 + 16) 8 64
  f := Sbpf.storeAt f (table + 64 + 24) 8 64
  f := Sbpf.storeAt f (table + 64 + 32) 8 code.size.toUInt64
  f := Sbpf.storeAt f (table + 128) 4 7
  f := Sbpf.storeAt f (table + 128 + 4) 4 3   -- a string table
  f := Sbpf.storeAt f (table + 128 + 24) 8 (64 + code.size).toUInt64
  f := Sbpf.storeAt f (table + 128 + 32) 8 names.size.toUInt64
  return f

/-- One instruction: opcode, registers, 16-bit offset, 32-bit constant. -/
def ins (b : ByteArray) (opc dst src off imm : UInt64) : ByteArray :=
  Fast.push32 (Fast.push16 ((b.push opc.toUInt8).push ((src <<< 4) ||| dst).toUInt8) off) imm

/-- A 64-bit constant into a register: two slots. -/
def wideConstant (b : ByteArray) (dst v : UInt64) : ByteArray :=
  ins (ins b 0x18 dst 0 0 v) 0 0 0 0 (v >>> 32)

def heap : UInt64 := 0x300000000
def dataAddress : UInt64 := Sbpf.inputStart + 96

/-- A program that lists `ranges` (address, length) on the heap, hashes `count` of them, and copies the
hash into the account's data. -/
def hashing (ranges : Array (UInt64 × UInt64)) (count : UInt64) : Sbpf.Program := Id.run do
  let mut b := wideConstant ByteArray.empty 1 heap
  let mut at_ : UInt64 := 0
  for r in ranges do
    b := ins (wideConstant b 2 r.1) 0x7b 1 2 at_ 0
    b := ins (wideConstant b 2 r.2) 0x7b 1 2 (at_ + 8) 0
    at_ := at_ + 16
  b := wideConstant b 2 count
  b := wideConstant b 3 (heap + 4096)
  let callAt := b.size / 8
  b := ins b 0x85 0 0 0 0
  b := wideConstant b 4 dataAddress
  for w in [0:4] do
    b := ins (ins b 0x79 5 3 (8 * w.toUInt64) 0) 0x7b 4 5 (8 * w.toUInt64) 0
  b := ins (ins b 0xb7 0 0 0 0) 0x95 0 0 0 0
  let p := Sbpf.load (wrap b)
  return { p with syscalls := p.syscalls.set! callAt Sbpf.sysSha256 }

def noRanges : Array (UInt64 × UInt64) := Array.emptyWithCapacity 4

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

def run (label : String) (p : Sbpf.Program) (budget : UInt64) (expected : ByteArray) : IO Unit := do
  let programId := key "program"
  let clock : Sbpf.Clock := ⟨1, 0, 0, 0, 0⟩
  let metas : Array Sbpf.Meta := #[⟨0, false, true⟩]
  let accounts : Array Sbpf.Account := #[⟨key "account", programId, 1000000, Sbpf.zeros ByteArray.empty 64, false⟩]
  let m := { (Sbpf.Machine.create clock budget).add programId p with interpret := true }
  let st := Sbpf.process m accounts programId metas ByteArray.empty
  let hashed := st.accounts[0]!.data.extract 0 32
  IO.println s!"{label}: {Sbpf.outcome st}, {st.units} of {budget} units{if expected.size == 0 then "" else s!", the hash as expected: {hashed == expected}"}"

def main : IO Unit := do
  let zeros := Sbpf.zeros ByteArray.empty 150
  -- within the budget: 100 bytes, none, 50 more (the heap is zeros there)
  let three := ((noRanges.push (heap + 8192, 100)).push (heap + 8192, 0)).push (heap + 16384, 50)
  run "three ranges, within the budget" (hashing three 3) 10000 (Sha256.hash zeros)
  run "no ranges" (hashing noRanges 0) 10000 (Sha256.hash ByteArray.empty)
  -- the first range costs more than the budget has; the second cannot be read: the budget ends it
  let past := (noRanges.push (heap, 32768)).push (0x700000000, 10)
  run "a range past the budget, then one that cannot be read" (hashing past 2) 5000 ByteArray.empty
  -- a range that cannot be read, within the budget
  let bad := noRanges.push (0x700000000, 10)
  run "a range that cannot be read" (hashing bad 1) 5000 ByteArray.empty
  -- more ranges than a call may have
  run "20,001 ranges" (hashing noRanges 20001) 5000 ByteArray.empty
  -- many ranges, the budget running out part way: the work stops there
  let mut many : Array (UInt64 × UInt64) := Array.emptyWithCapacity 1000
  for _ in [0:1000] do
    many := many.push (heap, 32768)
  run "1,000 ranges of 32 KiB, the budget for a few" (hashing many 1000) 200000 ByteArray.empty
