import Solana.Bank
import Encoding.Hex

/-! A program deployed from its file (`Bank.deploy`, what `leansol tx --program` does) has the two accounts
the upgradeable loader keeps for one: the program's account, executable, holding tag 2 (`Program`) and the
address of its program data account, the one derived from the program's address with the loader's; and that
account, holding tag 3 (`ProgramData`), the slot it was deployed in, no upgrade authority, and from byte 45
the file. Both are exempt from rent. The program runs, and a transaction calling it is charged for loading
both accounts, the program data account's 45 + 352 bytes included. `leansol tx` used to give the program an
account of 36 zero bytes (tag 0: uninitialized) and no program data account. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

def main : IO Unit := do
  let elf ← IO.FS.readBinFile "tests/programs/noop.so"
  let id := key "deployed program"
  let mut bank := Bank.create ⟨5, 0, 0, 0, 0⟩
  bank := bank.deploy id elf (Sbpf.load elf)
  let program := bank.get id
  let holder := (Sbpf.findProgramAddress #[id] Sbpf.loaderId).1
  IO.println s!"program: owner loader {program.owner == Sbpf.loaderId}, executable {program.executable}, {program.data.size} bytes, tag {Wire.u32 program.data 0}"
  IO.println s!"  names {Base58.encode (program.data.extract 4 36)}, the derived address {program.data.extract 4 36 == holder}"
  IO.println s!"  {program.lamports} lamports, exempt from rent {program.lamports == bank.machine.rentMinimum program.data.size}"
  let data := bank.get holder
  IO.println s!"program data: owner loader {data.owner == Sbpf.loaderId}, executable {data.executable}, {data.data.size} bytes, tag {Wire.u32 data.data 0}"
  IO.println s!"  deployed in slot {Wire.u64 data.data 4}, upgrade authority {if Wire.u8 data.data 12 == 0 then "none" else "some"}, header {Hex.encode (data.data.extract 0 45)}"
  IO.println s!"  the code is the file {data.data.extract 45 data.data.size == elf}"
  IO.println s!"  {data.lamports} lamports, exempt from rent {data.lamports == bank.machine.rentMinimum data.data.size}"
  -- a transaction that calls it
  let payer := Ed25519.publicKey (key "payer")
  bank := bank.set ⟨payer, Sbpf.systemProgram, 1000000000, ByteArray.empty, false⟩
  let call : Tx.Instruction := ⟨id, #[], ByteArray.empty⟩
  let tx := Tx.sign (Tx.compile payer #[call] (key "blockhash")) #[key "payer"]
  let r := bank.process tx true
  IO.println s!"a call: {if r.error == "" then "success" else r.error}, {r.units} units"
  -- payer 64, program 64 + 36, program data 64 + 45 + 352
  IO.println s!"  loaded {r.loaded} bytes (the program data account's {64 + data.data.size} among them)"
