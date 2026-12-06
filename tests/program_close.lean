import Solana.Bank

/-! A program of the upgradeable loader that is closed can no longer be called, even by a bank that ran it
before. Closing a program empties its program data account and moves all its lamports out, so the account
is gone once the transaction is kept; the program account stays, still pointing at it. Agave puts a
tombstone in its program cache when the loader closes a program (`ProgramCacheEntryType::Closed`,
programs/bpf_loader/src/lib.rs:781 in Agave 4.3.2), and a call to it is refused with "Program is not
deployed" (programs/bpf_loader/src/lib.rs:135-140).

Here: the counter program is deployed, called, closed, and called again from a later slot. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8
def u64le (v : UInt64) : ByteArray := Wire.putU64 (ByteArray.emptyWithCapacity 8) v
def u32le (v : UInt64) : ByteArray := Wire.putU32 (ByteArray.emptyWithCapacity 4) v

def system : ByteArray := Sbpf.systemProgram
def loader : ByteArray := Sbpf.loaderId
def rent : ByteArray := Base58.decode "SysvarRent111111111111111111111111111111111"
def clock : ByteArray := Base58.decode "SysvarC1ock11111111111111111111111111111111"

def w (k : ByteArray) : Tx.Key := ⟨k, false, true⟩
def ws (k : ByteArray) : Tx.Key := ⟨k, true, true⟩
def r (k : ByteArray) : Tx.Key := ⟨k, false, false⟩
def rs (k : ByteArray) : Tx.Key := ⟨k, true, false⟩

def tagged (program : ByteArray) (tag : UInt64) (fields : ByteArray) (accounts : Array Tx.Key) : Tx.Instruction :=
  ⟨program, accounts, u32le tag ++ fields⟩

def createAccount (source fresh : ByteArray) (lamports space : UInt64) (owner : ByteArray) : Tx.Instruction :=
  tagged system 0 (u64le lamports ++ u64le space ++ owner) #[ws source, ws fresh]

/-- A transaction paid for by the payer and signed by it and by the holders of `seeds`. -/
def signed (label : String) (bank : Bank.Bank) (seeds : Array ByteArray) (instructions : Array Tx.Instruction) : IO Bank.Bank := do
  let tx := Tx.sign (Tx.compile (Ed25519.publicKey (key "payer")) instructions bank.blockhash) (seeds.push (key "payer"))
  let result := bank.process (Tx.parse tx.serialize) true
  IO.println s!"{label}: {if result.error == "" then "success" else "refused"}"
  return result.bank

def showAccount (bank : Bank.Bank) (name : String) (k : ByteArray) : IO Unit := do
  let a := bank.get k
  if a.lamports == 0 then
    IO.println s!"  {name}: no such account"
  else
    IO.println s!"  {name}: {a.lamports} lamports, {a.data.size} bytes"

def main : IO Unit := do
  let payer := Ed25519.publicKey (key "payer")
  let alice := Ed25519.publicKey (key "alice")
  let mut bank := (Bank.create ⟨0, 0, 0, 0, 0⟩).withBlockhash (key "blockhash")
  bank := bank.set ⟨payer, system, 10000000000, ByteArray.empty, false⟩
  bank := bank.set ⟨alice, system, 2000000000, ByteArray.empty, false⟩
  -- the code, uploaded into a buffer, 900 bytes a transaction
  let code ← IO.FS.readBinFile "tests/programs/counter.so"
  let buffer := Ed25519.publicKey (key "a buffer")
  let size := 37 + code.size
  bank ← signed "create a buffer" bank #[key "a buffer"] #[createAccount payer buffer ((128 + size).toUInt64 * 6960) size.toUInt64 loader,
    tagged loader 0 ByteArray.empty #[w buffer, r payer]]
  for i in [0:(code.size + 899) / 900] do
    let chunk := code.extract (900 * i) (if 900 * i + 900 < code.size then 900 * i + 900 else code.size)
    bank ← signed s!"write piece {i}" bank #[] #[tagged loader 1 (u32le (900 * i).toUInt64 ++ u64le chunk.size.toUInt64 ++ chunk) #[w buffer, rs payer]]
  let program := Ed25519.publicKey (key "deployed program")
  let (programData, _) := Sbpf.findProgramAddress #[program] loader
  bank ← signed "deploy the program" bank #[key "deployed program"] #[createAccount payer program 1141440 36 loader,
    tagged loader 2 (u64le (2 * code.size).toUInt64) #[ws payer, w programData, w program, w buffer, r rent, r clock, r system, rs payer]]
  -- called from the slot after it was deployed
  bank := bank.withClock ⟨2, 0, 0, 0, 0⟩
  let tally := Ed25519.publicKey (key "tally")
  bank ← signed "call the program" bank #[key "tally"] #[createAccount payer tally 946560 8 program,
    ⟨program, #[w tally], ByteArray.empty.push 0⟩, ⟨program, #[w tally], ByteArray.empty.push 1⟩]
  IO.println s!"  tally {Wire.u64 (bank.get tally).data 0}"
  -- closed: its program data's lamports go to alice
  bank := bank.withClock ⟨3, 0, 0, 0, 0⟩
  bank ← signed "close the program" bank #[] #[tagged loader 5 ByteArray.empty #[w programData, w alice, rs payer, w program]]
  showAccount bank "program" program
  showAccount bank "program data" programData
  -- and called again, in a later slot: it is not deployed any more
  bank := bank.withClock ⟨4, 0, 0, 0, 0⟩
  bank ← signed "call the closed program" bank #[] #[⟨program, #[w tally], ByteArray.empty.push 1⟩]
  IO.println s!"  tally {Wire.u64 (bank.get tally).data 0}"
