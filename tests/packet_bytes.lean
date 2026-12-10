import Solana.Bank

/-! The system and upgradeable loader programs read at most 1232 bytes of an instruction (`Native.packetBytes`).
Agave decodes their instructions with `limited_deserialize(data, PACKET_DATA_SIZE)` (solana-bincode 4.0:
bincode with a limit of 1232 bytes): an instruction whose fields run past 1232 bytes fails with
InvalidInstructionData, though a transaction of the v1 layout may carry more. On mainnet block 477507743 a
loader Write of 3,400 bytes was refused there and written here (upstream e7ac45f).

Each case is one transaction: a loader Write whose fields end at byte 1232, then at 1233, and a
TransferWithSeed whose seed takes it past 1232 bytes (refused as InvalidInstructionData, before its seed is
found too long for an address). -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8
def u64le (v : UInt64) : ByteArray := Wire.putU64 (ByteArray.emptyWithCapacity 8) v
def u32le (v : UInt64) : ByteArray := Wire.putU32 (ByteArray.emptyWithCapacity 4) v

def system : ByteArray := Sbpf.systemProgram
def loader : ByteArray := Sbpf.loaderId

def w (k : ByteArray) : Tx.Key := ⟨k, false, true⟩
def ws (k : ByteArray) : Tx.Key := ⟨k, true, true⟩
def rs (k : ByteArray) : Tx.Key := ⟨k, true, false⟩

def tagged (program : ByteArray) (tag : UInt64) (fields : ByteArray) (accounts : Array Tx.Key) : Tx.Instruction :=
  ⟨program, accounts, u32le tag ++ fields⟩

def payer : ByteArray := Ed25519.publicKey (key "payer")

/-- `n` bytes of 7. -/
def sevens (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for _ in [0:n] do
    b := b.push 7
  return b

/-- Write { offset 0, `n` bytes } into `buffer`: 4 + 4 + 8 bytes before the bytes. -/
def write (buffer : ByteArray) (n : Nat) : Tx.Instruction :=
  tagged loader 1 (u32le 0 ++ u64le n.toUInt64 ++ sevens n) #[w buffer, rs payer]

def signed (label : String) (bank : Bank.Bank) (seeds : Array ByteArray) (instructions : Array Tx.Instruction) : IO Bank.Bank := do
  let tx := Tx.sign (Tx.compile payer instructions bank.blockhash) (seeds.push (key "payer"))
  let ix := instructions[instructions.size - 1]!
  let result := bank.process (Tx.parse tx.serialize) true
  IO.println s!"{label} ({ix.data.size} bytes): {if result.error == "" then "success" else result.error}"
  return result.bank

def main : IO Unit := do
  let mut bank := (Bank.create ⟨0, 0, 0, 0, 0⟩).withBlockhash (key "blockhash")
  bank := bank.set ⟨payer, system, 10000000000, ByteArray.empty, false⟩
  let buffer := Ed25519.publicKey (key "buffer")
  let size : Nat := 37 + 2000
  bank ← signed "create a buffer" bank #[key "buffer"] #[tagged system 0 (u64le ((128 + size).toUInt64 * 6960) ++ u64le size.toUInt64 ++ loader) #[ws payer, ws buffer],
    tagged loader 0 ByteArray.empty #[w buffer, rs payer]]
  bank ← signed "write, ending at byte 1232" bank #[] #[write buffer 1216]
  bank ← signed "write, ending at byte 1233" bank #[] #[write buffer 1217]
  IO.println s!"  the buffer's bytes 37 + 1215 and 37 + 1216: {(bank.get buffer).data.get! (37 + 1215)}, {(bank.get buffer).data.get! (37 + 1216)}"
  -- TransferWithSeed { lamports, seed, owner }: 4 + 8 + 8 + the seed + 32
  let seed := Sbpf.zeros ByteArray.empty 1200
  let _ ← signed "transfer with a seed of 1200 bytes" bank #[] #[tagged system 11
    (u64le 1 ++ u64le seed.size.toUInt64 ++ seed ++ system) #[w (key "derived"), rs payer, w payer]]
  let short := Sbpf.zeros ByteArray.empty 33
  let _ ← signed "transfer with a seed of 33 bytes" bank #[] #[tagged system 11
    (u64le 1 ++ u64le short.size.toUInt64 ++ short ++ system) #[w (key "derived"), rs payer, w payer]]
