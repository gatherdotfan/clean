import Solana.Bank
import Encoding.Hex

/-! Return data starts empty for each program that runs. Agave sets it to the program's address and no
bytes as each instruction begins, top-level or called (`set_return_data(program_id, Vec::new())` in
`process_executable_chain`, program-runtime/src/invoke_context.rs:644-645 in 4.4.1), so a program
that asks for return data before setting any sees none, whatever ran before it. Small programs,
assembled here, run in one transaction: one sets return data from its account's data, one reads
return data and writes its length and first bytes into its own account. -/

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
/-- where the instruction's first account's data starts in the program's input -/
def dataAddress : UInt64 := Sbpf.inputStart + 96

/-- A program that, if `set`, makes the first 4 bytes of its first account's data its return data, and
then, if `get`, asks for up to 64 bytes of return data and writes the length it is told, then the first 8
bytes it got, into that account's data. -/
def program (set get : Bool) : Sbpf.Program := Id.run do
  let mut b := ByteArray.empty
  let mut calls : Array (Nat × UInt64) := #[]
  if set then
    b := wideConstant b 1 dataAddress
    b := ins b 0xb7 2 0 0 4
    calls := calls.push (b.size / 8, Sbpf.sysSetReturn)
    b := ins b 0x85 0 0 0 0
  if get then
    b := wideConstant b 1 heap
    b := ins b 0xb7 2 0 0 64
    b := wideConstant b 3 (heap + 128)
    calls := calls.push (b.size / 8, Sbpf.sysGetReturn)
    b := ins b 0x85 0 0 0 0
    b := wideConstant b 4 dataAddress
    b := ins b 0x7b 4 0 0 0
    b := wideConstant b 1 heap
    b := ins (ins b 0x79 5 1 0 0) 0x7b 4 5 8 0
  b := ins (ins b 0xb7 0 0 0 0) 0x95 0 0 0 0
  let mut p := Sbpf.load (wrap b)
  for c in calls do
    p := { p with syscalls := p.syscalls.set! c.1 c.2 }
  return p

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

def main : IO Unit := do
  let setter := key "setter"
  let getter := key "getter"
  let both := key "sets, then gets"
  let payer := Ed25519.publicKey (key "payer")
  let mut bank := (Bank.create ⟨1, 0, 0, 0, 0⟩).withBlockhash (key "blockhash")
  bank := bank.addProgram setter (program true false)
  bank := bank.addProgram getter (program false true)
  bank := bank.addProgram both (program true true)
  bank := bank.set ⟨payer, Sbpf.systemProgram, 10000000000, ByteArray.empty, false⟩
  -- the bytes the setters return, and the accounts the readers write into
  let source := key "source"
  bank := bank.set ⟨source, setter, 1000000, "ret!".toUTF8 ++ Sbpf.zeros ByteArray.empty 60, false⟩
  let bothSource := key "both's account"
  bank := bank.set ⟨bothSource, both, 1000000, "own!".toUTF8 ++ Sbpf.zeros ByteArray.empty 60, false⟩
  let sink := key "sink"
  let cases : Array (String × Array Tx.Instruction) := #[
    ("one program sets return data, the next asks for it",
      #[⟨setter, #[⟨source, false, false⟩], ByteArray.empty⟩, ⟨getter, #[⟨sink, false, true⟩], ByteArray.empty⟩]),
    ("one program sets return data, a transfer runs, the next asks for it",
      #[⟨setter, #[⟨source, false, false⟩], ByteArray.empty⟩,
        ⟨Sbpf.systemProgram, #[⟨payer, true, true⟩, ⟨payer, true, true⟩],
          Wire.putU64 (Wire.putU32 ByteArray.empty 2) 1⟩,
        ⟨getter, #[⟨sink, false, true⟩], ByteArray.empty⟩]),
    ("a program sets return data and asks for it", #[⟨both, #[⟨bothSource, false, true⟩], ByteArray.empty⟩]),
    ("a program sets return data, the next sets its own and asks for it",
      #[⟨setter, #[⟨source, false, false⟩], ByteArray.empty⟩, ⟨both, #[⟨bothSource, false, true⟩], ByteArray.empty⟩])]
  for c in cases do
    let label := c.1
    let instructions := c.2
    -- the readers' accounts start as they were
    bank := bank.set ⟨sink, getter, 1000000, Sbpf.zeros ByteArray.empty 64, false⟩
    bank := bank.set ⟨bothSource, both, 1000000, "own!".toUTF8 ++ Sbpf.zeros ByteArray.empty 60, false⟩
    let tx := Tx.sign (Tx.compile payer instructions bank.blockhash) #[key "payer"]
    let r := bank.process (Tx.parse tx.serialize) true
    bank := r.bank
    let written := if instructions[instructions.size - 1]!.program == both then (bank.get bothSource).data
      else (bank.get sink).data
    let mut got := ""
    for i in [8:16] do
      if written[i]! != 0 then
        got := got.push (Char.ofNat written[i]!.toNat)
    IO.println s!"{label}: {if r.error == "" then "success" else r.error}"
    IO.println s!"  told {Wire.u64 written 0} bytes, got \"{got}\""
    let last := r.returnData
    let from_ := if last.extract 0 32 == setter then "the setter" else if last.extract 0 32 == getter then "the getter"
      else if last.extract 0 32 == both then "the program that sets and gets" else "no program"
    IO.println s!"  the transaction's return data: {last.size - min last.size 32} bytes, from {from_}"
