import Solana.Bank

/-! The system calls' edges, against Agave.

`tests/programs/syscall_probe.so` is an sBPF v0 program assembled by
`tests/programs/syscall-probe` instruction by instruction. Each value of its
one byte of data makes it do one thing Agave's runtime refuses or allows for a
reason of its own: logs that are not UTF-8, too many seeds or too long a seed,
fields of data, buffers that overlap, pointers that are not aligned, the memory
below and between the read-only sections, and calls into the loaders or with
too much data. `oracle syscalls` runs the same transactions on Agave; the two
reports must be the same, line for line. `make oracle` checks it against Agave 4.3. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

def modes : Array String := #[
  "logs a message", "logs bytes that are not UTF-8", "logs UTF-8 of two and three bytes",
  "derives an address from 16 seeds", "derives an address from 17 seeds", "derives an address from a seed of 33 bytes",
  "finds an address from 17 seeds", "logs 64 fields of data", "logs 65 fields of data",
  "copies 8 bytes onto themselves shifted by one", "copies 8 bytes to just after themselves",
  "moves 8 bytes onto themselves shifted by one", "gets return data into a buffer that overlaps the program id",
  "finds an address, with the bump inside the address", "finds an address from one seed",
  "gets the clock to an address that is not aligned", "derives an address, with the seeds at an address that is not aligned",
  "reads the first byte of the read-only region", "reads a byte between the code and the constants",
  "reads the byte after the constants", "calls the upgradeable loader to write a buffer",
  "calls the upgradeable loader to upgrade", "calls the second BPF loader",
  "calls the system program with 10,240 bytes of data", "calls the system program with 10,241 bytes of data",
  "gets the rent to an address that is not aligned",
  "gets the epoch rewards to an address aligned to 8 but not 16",
  "gets the epoch rewards to an address aligned to 16",
  "gets the epoch schedule to an address that is not aligned",
  "gets the last restart slot to an address that is not aligned",
  "compares memory, with the result at an address not aligned to 4",
  "logs data, with the fields at an address that is not aligned",
  "computes a modular power, with its parameters at an address that is not aligned",
  "hashes with Poseidon, with the inputs at an address that is not aligned",
  "hashes with SHA-256, with the inputs at an address that is not aligned",
  "calls the system program, with the instruction at an address that is not aligned",
  "calls the system program, with the signers' seeds at an address that is not aligned",
  "calls the system program, with its accounts at an address that is not aligned",
  "calls the deprecated BPF loader",
  "calls the native loader",
  "calls the upgradeable loader to close an account",
  "calls the upgradeable loader to set an authority, checked",
  "calls the upgradeable loader to extend a program, checked",
  "calls the upgradeable loader with no data",
  "calls the Ed25519 precompile",
  "calls the secp256k1 precompile",
  "calls the secp256r1 precompile",
  "calls the fourth loader",
  "divides by zero, with the divisor in a register",
  "calls through a register to an address outside the code",
  "calls itself through a register until the calls are too deep",
  "calls a system call that does not exist",
  "calls the system program with a true view of an account",
  "calls the system program with a view whose key is a copy",
  "calls the system program with a view whose owner is a copy",
  "calls the system program with a view whose balance is a copy",
  "calls the system program with a view whose data is a copy",
  "calls the system program with a view that says the data is longer than it may grow",
  "calls the system program with its views in read-only memory",
  "calls the system program with its views in the instruction's data",
  "calls the system program from Rust with a true view of an account",
  "calls the system program from Rust with a second view whose cells are at address 0",
  "calls the system program from Rust with a view whose data cell points at a copy",
  "calls itself, which is not one of its accounts",
  "gets the instruction before it, with the header at an address that is not aligned",
  "gets the instruction before it, with the header at an address that is aligned"]

def inputAt : UInt64 := 0x400000000

def main : IO Unit := do
  let probe := key "syscall probe"
  let payer := Ed25519.publicKey (key "payer")
  let alice := Ed25519.publicKey (key "alice")
  let blockhash := Base58.decode "CmpNeggWJ4JaWJeJ8YKN1Zypmk7uvQq3PECGUCAEMbky"
  let mut bank := (Bank.create ⟨0, 0, 0, 0, 0⟩).withBlockhash blockhash
  bank := bank.addProgram probe (Sbpf.load (← IO.FS.readBinFile "tests/programs/syscall_probe.so"))
  bank := bank.set ⟨payer, Sbpf.systemProgram, 10000000000, ByteArray.empty, false⟩
  bank := bank.set ⟨alice, Sbpf.systemProgram, 2000000000, ByteArray.empty, false⟩
  IO.println s!"blockhash {Base58.encode blockhash}"
  for mode in [0:modes.size] do
    -- from mode 52 the probe is given alice, writable, and the system program; mode 59 also carries an account view of her in its data;
    -- from mode 64 an instruction of mode 0 comes first
    let accounts : Array Tx.Key := if mode >= 52 then #[⟨alice, false, true⟩, ⟨Sbpf.systemProgram, false, false⟩] else #[]
    let mut data := ByteArray.empty.push mode.toUInt8
    if mode == 59 then
      data := Fast.pushZeros data 7
      for word in #[inputAt + 16, inputAt + 80, 0, inputAt + 96, inputAt + 48, 0, 0x100] do
        data := Wire.putU64 data word
    -- from mode 64 the probe looks at the instruction before it: one of mode 0
    let first : Array Tx.Instruction := if mode >= 64 then #[⟨probe, #[], ByteArray.empty.push 0⟩] else #[]
    let tx := Tx.sign (Tx.compile payer (first.push ⟨probe, accounts, data⟩) bank.blockhash) #[key "payer"]
    let r := bank.process (Tx.parse tx.serialize) true
    bank := r.bank
    IO.println s!"{modes[mode]!}: {if r.error == "" then "success" else r.error}, fee {r.fee}, {r.units} units"
    IO.println s!"  signature {Base58.encode tx.signatures[0]!}"
    for line in r.logs do
      IO.println s!"  log: {line}"
    IO.println s!"  payer {(bank.get payer).lamports}, alice {(bank.get alice).lamports}"
