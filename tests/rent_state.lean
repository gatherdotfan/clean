import Solana.Bank

/-! Rent after a transaction, as SIMD-0392 has it (Agave's `relax_post_exec_min_balance_check`, on on
mainnet): an account that holds anything counts as rent-exempt before a transaction. After it, the account
may be empty or exempt, or below the minimum if it kept its owner, did not grow and holds no less than it
did. So an old account below the minimum (from before rent-paying accounts were refused) may be topped up,
but neither a transfer nor a fee may take from it. Before, it was the other way round: such an account could
be drawn on but not given anything. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

def transfer (source dest : ByteArray) (lamports : UInt64) : Tx.Instruction :=
  ⟨Sbpf.systemProgram, #[⟨source, true, true⟩, ⟨dest, false, true⟩], Wire.putU64 (Wire.putU32 ByteArray.empty 2) lamports⟩

def send (label : String) (bank : Bank.Bank) (payer : String) (signers : Array String) (instructions : Array Tx.Instruction)
    (watch : Array String) : IO Bank.Bank := do
  let mut seeds : Array ByteArray := Array.emptyWithCapacity signers.size
  for name in signers do
    seeds := seeds.push (key name)
  let tx := Tx.sign (Tx.compile (Ed25519.publicKey (key payer)) instructions bank.blockhash) seeds
  let r := bank.process (Tx.parse tx.serialize) true
  let mut line := s!"{label}: {if r.error == "" then "success" else r.error}, fee {r.fee}"
  for name in watch do
    line := line ++ s!", {name} {(r.bank.get (Ed25519.publicKey (key name))).lamports}"
  IO.println line
  return r.bank

def main : IO Unit := do
  let system := Sbpf.systemProgram
  let other := key "some program"
  let mut bank := (Bank.create ⟨0, 0, 0, 0, 0⟩).withBlockhash (Sha256.hash "rent state".toUTF8)
  let least := Bank.minimumBalance bank 0
  IO.println s!"the minimum for an account with no data: {least}"

  -- the rule itself, on Codex's numbers and around them
  let cases : Array (String × UInt64 × Nat × ByteArray × UInt64 × Nat × ByteArray) := #[
    ("below the minimum, given one lamport", least - 2, 0, system, least - 1, 0, system),
    ("below the minimum, unchanged", least - 1, 0, system, least - 1, 0, system),
    ("below the minimum, 5,000 taken", least - 1, 0, system, least - 5001, 0, system),
    ("below the minimum, emptied", least - 1, 0, system, 0, 0, system),
    ("below the minimum, topped up to it", least - 1, 0, system, least, 0, system),
    ("exempt, drawn below the minimum", least, 0, system, least - 1, 0, system),
    ("new, funded below the minimum", 0, 0, system, least - 1, 0, system),
    ("below the minimum, given more and a new owner", least - 2, 0, system, least - 1, 0, other),
    ("below the minimum, given more and grown", 1000000, 200, system, 1000001, 201, system),
    ("below the minimum, given more and shrunk", 1000000, 200, system, 1000001, 100, system)]
  for c in cases do
    let (label, l0, s0, o0, l1, s1, o1) := c
    IO.println s!"{label}: {Bank.rentAllowed bank l0 s0 o0 l1 s1 o1}"

  -- whole transactions
  let payer := Ed25519.publicKey (key "payer")
  let legacy := Ed25519.publicKey (key "legacy")
  let poorPayer := Ed25519.publicKey (key "poor payer")
  bank := bank.set ⟨payer, system, 10000000000, ByteArray.empty, false⟩
  bank := bank.set ⟨legacy, system, least - 2, ByteArray.empty, false⟩
  bank := bank.set ⟨poorPayer, system, least - 1, ByteArray.empty, false⟩
  bank ← send "a top-up to an account below the minimum" bank "payer" #["payer"] #[transfer payer legacy 1] #["legacy"]
  bank ← send "a transfer from an account below the minimum" bank "payer" #["payer", "legacy"] #[transfer legacy payer 1] #["legacy"]
  bank ← send "a fee from a payer below the minimum" bank "poor payer" #["poor payer"] #[transfer poorPayer payer 0] #["poor payer"]
  let five := Ed25519.publicKey (key "five thousand")
  bank := bank.set ⟨five, system, 5000, ByteArray.empty, false⟩
  bank ← send "a fee that empties a payer below the minimum" bank "five thousand" #["five thousand"]
    #[transfer five legacy 0] #["five thousand", "legacy"]
  let _ := bank
