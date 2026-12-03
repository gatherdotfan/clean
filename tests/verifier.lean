import Solana.Bank
import Encoding.Hex

/-! The verifier: what the loader checks in a program's instructions before it
deploys it.

Each case is a program that works (counter.so for sBPF v0, the sysvar probe
for v1, v2 and v3) with a few instructions replaced: by an opcode the
version does not have, a jump out of the code or into the second slot of a
64-bit constant, a quotient by the constant 0, a shift too far, a byte swap of
no width, a write to r10, a register above 10, a call through a register that
is none. Agave refuses to deploy each of them. A few cases change instructions
in ways the verifier allows, and those programs deploy. An upgrade is checked
the same way. Then the files themselves: headers, tables and sections that
Agave's ELF parser refuses (a big-endian file, a wrong header size, a section
past the end or named twice `.text`, a writable section, a malformed dynamic
table, and for v3 any byte of the identification that is not as it must be).

`tests/oracle` runs the same transactions on Agave (`oracle verifier`), from
the same table; `make oracle` requires the two reports to be identical. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8
def u64le (v : UInt64) : ByteArray := Wire.putU64 (ByteArray.emptyWithCapacity 8) v
def address (text : String) : ByteArray := Base58.decode text

def system : ByteArray := Sbpf.systemProgram
def loader : ByteArray := Sbpf.loaderId
def rent : ByteArray := address "SysvarRent111111111111111111111111111111111"
def clock : ByteArray := address "SysvarC1ock11111111111111111111111111111111"

def w (k : ByteArray) : Tx.Key := ⟨k, false, true⟩
def ws (k : ByteArray) : Tx.Key := ⟨k, true, true⟩
def r (k : ByteArray) : Tx.Key := ⟨k, false, false⟩
def rs (k : ByteArray) : Tx.Key := ⟨k, true, false⟩

def tagged (program : ByteArray) (tag : UInt64) (fields : ByteArray) (accounts : Array Tx.Key) : Tx.Instruction :=
  ⟨program, accounts, Wire.putU32 ByteArray.empty tag ++ fields⟩

def createAccount (source fresh : ByteArray) (lamports space : UInt64) (owner : ByteArray) : Tx.Instruction :=
  tagged system 0 (u64le lamports ++ u64le space ++ owner) #[ws source, ws fresh]

def send (label : String) (bank : Bank.Bank) (tx : Tx.Transaction) : IO Bank.Bank := do
  let result := bank.process (Tx.parse tx.serialize) true
  IO.println s!"{label}: {if result.error == "" then "success" else result.error}, fee {result.fee}, {result.units} units"
  IO.println s!"  signature {Base58.encode tx.signatures[0]!}"
  for line in result.logs do
    IO.println s!"  log: {line}"
  let payer := Ed25519.publicKey (key "payer")
  let alice := Ed25519.publicKey (key "alice")
  IO.println s!"  payer {(result.bank.get payer).lamports}, alice {(result.bank.get alice).lamports}"
  return result.bank

/-- A transaction paid for by the usual payer and signed by it and by the holders of `seeds`. -/
def signed (label : String) (bank : Bank.Bank) (seeds : Array ByteArray) (instructions : Array Tx.Instruction) : IO Bank.Bank :=
  send label bank (Tx.sign (Tx.compile (Ed25519.publicKey (key "payer")) instructions bank.blockhash) (seeds.push (key "payer")))

def showAccount (bank : Bank.Bank) (name : String) (k : ByteArray) : IO Unit := do
  let a := bank.get k
  if a.lamports == 0 then
    IO.println s!"  {name}: no such account"
  else
    IO.println s!"  {name}: {a.lamports} lamports, {a.data.size} bytes, owner {Base58.encode a.owner}, data {Base58.encode (Sha256.hash a.data)}"

/-- A change to a program: which file, what it is, and the instructions put in (slot, eight bytes). The same
table is in tests/oracle/src/main.rs. -/
structure Case where
  file : Nat
  what : String
  changes : Array (Nat × String)

def cases : Array Case := #[
  ⟨0, "an opcode that is no instruction", #[(0, "0600000000000000")]⟩,
  ⟨0, "a 32-bit jump, which v0 does not have", #[(0, "1600000000000000")]⟩,
  ⟨0, "a v2 load in v0", #[(0, "8c00000000000000")]⟩,
  ⟨0, "an upper half, which v0 does not have", #[(0, "f700000000000000")]⟩,
  ⟨0, "a jump past the end", #[(0, "0500c80000000000")]⟩,
  ⟨0, "a jump before the start", #[(0, "0500feff00000000")]⟩,
  ⟨0, "a jump into the second slot of a constant", #[(60, "0500010000000000")]⟩,
  ⟨0, "a constant without its second slot", #[(0, "1800000000000000")]⟩,
  ⟨0, "a constant in the last slot", #[(114, "1800000000000000")]⟩,
  ⟨0, "a division by the constant 0", #[(0, "3700000000000000")]⟩,
  ⟨0, "a 32-bit remainder by the constant 0", #[(0, "9400000000000000")]⟩,
  ⟨0, "a shift by 64", #[(0, "6700000040000000")]⟩,
  ⟨0, "a 32-bit shift by 32", #[(0, "7400000020000000")]⟩,
  ⟨0, "a shift by a negative constant", #[(0, "c7000000ffffffff")]⟩,
  ⟨0, "a byte swap 8 bits wide", #[(0, "dc00000008000000")]⟩,
  ⟨0, "a move into r10", #[(0, "bf0a000000000000")]⟩,
  ⟨0, "r10 moved down by 64, in v0", #[(0, "070a0000c0ffffff")]⟩,
  ⟨0, "register 11 written", #[(0, "b70b000000000000")]⟩,
  ⟨0, "register 11 read", #[(0, "bfb0000000000000")]⟩,
  ⟨0, "a call through register 10", #[(0, "8d0000000a000000")]⟩,
  ⟨0, "a call through a negative register", #[(0, "8d000000ffffffff")]⟩,
  ⟨0, "allowed: a store through r10, a call through r9, a shift by 63, a swap, a negation, jumps to itself and to the end",
    #[(0, "7b1af8ff00000000"), (1, "8d00000009000000"), (2, "670000003f000000"), (3, "d400000010000000"),
      (4, "8700000000000000"), (5, "0500ffff00000000"), (6, "05006b0000000000")]⟩,
  ⟨1, "allowed in v1: r10 moved down by 64", #[(3, "070a0000c0ffffff")]⟩,
  ⟨1, "v1: r10 moved by 8", #[(3, "070a0000f8ffffff")]⟩,
  ⟨1, "v1: r10 moved by a subtraction", #[(3, "170a000040000000")]⟩,
  ⟨2, "v2: a constant in two slots", #[(3, "1800000000000000"), (4, "0000000000000000")]⟩,
  ⟨2, "v2: a load as v0 writes it", #[(3, "6100000000000000")]⟩,
  ⟨2, "v2: a 32-bit product with a constant", #[(3, "2400000003000000")]⟩,
  ⟨2, "v2: an unsigned quotient by the constant 0", #[(3, "5600000000000000")]⟩,
  ⟨2, "v2: a little-endian swap", #[(3, "d400000010000000")]⟩,
  ⟨2, "v2: a call through register 10", #[(3, "8da0000000000000")]⟩,
  ⟨2, "allowed in v2: a store, a load, a call through r9, an upper half, a store through r10",
    #[(3, "8700000000000000"), (4, "8c00000000000000"), (5, "8d90000000000000"), (6, "f700000001000000"),
      (7, "9f1af8ff00000000")]⟩,
  ⟨3, "v3: a call through register 10", #[(6, "8d0a000000000000")]⟩,
  ⟨3, "v3: r10 moved down by 64", #[(6, "070a0000c0ffffff")]⟩,
  ⟨3, "v3: a product as v2 writes it", #[(6, "8600000003000000")]⟩,
  ⟨3, "v3: a 32-bit jump past the end", #[(6, "1600ff7f00000000")]⟩,
  ⟨3, "allowed in v3: a 32-bit jump, a call through r9", #[(6, "1600000000000000"), (7, "8d09000000000000")]⟩]

/-- Where each file's instructions begin. -/
def textAt : Array Nat := #[120, 288, 288, 3144]

/-- Files the loader must refuse, and one it must accept, for what is in their headers and tables: the
same files with bytes replaced (file offset, hex). The same table is in tests/oracle/src/main.rs. -/
def fileCases : Array Case := #[
  ⟨0, "a big-endian file", #[(5, "02")]⟩,
  ⟨0, "a file of ELF version 0", #[(6, "00")]⟩,
  ⟨0, "an operating system ABI", #[(7, "03")]⟩,
  ⟨0, "an executable, not a shared object", #[(16, "0200")]⟩,
  ⟨0, "a header of version 0", #[(20, "00000000")]⟩,
  ⟨0, "a header 63 bytes long", #[(52, "3f00")]⟩,
  ⟨0, "program headers 55 bytes long", #[(54, "3700")]⟩,
  ⟨0, "section headers 65 bytes long", #[(58, "4100")]⟩,
  ⟨0, "no section name table", #[(62, "0000")]⟩,
  ⟨0, "program headers inside the file header", #[(32, "0800000000000000")]⟩,
  ⟨0, "a segment past the end of the file", #[(96, "0010000000000000")]⟩,
  ⟨0, "a first section that is not the null section", #[(1068, "01000000")]⟩,
  ⟨0, "a section name with no end", #[(1192, "11000000")]⟩,
  ⟨0, "two .text sections", #[(1192, "01000000")]⟩,
  ⟨0, "a section past the end of the file", #[(1224, "0010000000000000")]⟩,
  ⟨0, "a .bss section", #[(1047, "2e62737300")]⟩,
  ⟨0, "allowed: machine 263", #[(18, "0701")]⟩,
  ⟨1, "v1: relocation entries 8 bytes long", #[(67136, "0800000000000000")]⟩,
  ⟨1, "v1: an empty relocation table", #[(67120, "0000000000000000")]⟩,
  ⟨1, "v1: dynamic symbols at no section's address", #[(67168, "0100000000000000")]⟩,
  ⟨1, "v1: a writable .data section", #[(74356, "00")]⟩,
  ⟨3, "v3: machine 263", #[(18, "0701")]⟩,
  ⟨3, "v3: an ABI version", #[(8, "01")]⟩,
  ⟨3, "v3: padding that is not zero", #[(12, "01")]⟩,
  ⟨3, "v3: an operating system ABI", #[(7, "03")]⟩,
  ⟨3, "v3: a header of version 0", #[(20, "00000000")]⟩,
  ⟨3, "v3: a header 63 bytes long", #[(52, "3f00")]⟩,
  ⟨3, "v3: a big-endian file", #[(5, "02")]⟩,
  ⟨3, "v3: a file of ELF version 0", #[(6, "00")]⟩,
  ⟨1, "v1: a relocation of type 2", #[(68008, "02")]⟩,
  ⟨1, "v1: a relocation of type 0", #[(68008, "00")]⟩,
  ⟨1, "allowed v1: a relocation of type 1", #[(68008, "01")]⟩,
  ⟨1, "v1: a call naming symbol 18 of 18", #[(73404, "12000000")]⟩,
  ⟨1, "v1: a call to a system call no one provides", #[(67719, "78")]⟩,
  ⟨1, "v1: a call to sol_alloc_free_", #[(67869, "736f6c5f616c6c6f635f667265655f00")]⟩,
  ⟨1, "v1: a call to sol_get_fees_sysvar", #[(67869, "736f6c5f6765745f666565735f737973766172")]⟩,
  ⟨1, "v1: a function outside .text", #[(67288, "1000000000000000")]⟩,
  ⟨1, "v1: a function at address 0", #[(67288, "0000000000000000")]⟩,
  ⟨1, "v1: a function symbol of no type", #[(67284, "10")]⟩,
  ⟨1, "allowed v1: a function named entrypoint", #[(67280, "0e000000")]⟩,
  ⟨1, "v1: a function's name past its table", #[(67280, "36010000")]⟩,
  ⟨1, "allowed v1: a function with an empty name", #[(67280, "35010000")]⟩,
  ⟨1, "allowed v1: a call to the entry point by symbol", #[(73404, "02000000")]⟩,
  ⟨1, "v1: two functions named entrypoint", #[(73404, "02000000"), (67280, "0e000000")]⟩,
  ⟨1, "v1: a constant's address of 0", #[(556, "00000000"), (564, "00000000")]⟩,
  ⟨1, "v1: a relocation outside the file", #[(68000, "00ffffff00000000")]⟩,
  ⟨1, "allowed v1: a relocation in the file's last 8 bytes", #[(68000, "e024010000000000")]⟩,
  ⟨1, "v1: a relocation in the file's last 4 bytes", #[(68000, "e424010000000000")]⟩,
  ⟨1, "v1: a call past the code", #[(300, "ffffff7f")]⟩,
  ⟨1, "v1: a call before the code", #[(300, "fdffffff")]⟩,
  ⟨1, "allowed v1: a call to the last instruction", #[(300, "6d1e0000")]⟩,
  ⟨1, "v1: a call to just past the code", #[(300, "6e1e0000")]⟩,
  ⟨2, "v2: a call to a system call no one provides", #[(65127, "78")]⟩,
  ⟨0, "a .text at an address other than its offset", #[(1144, "8000000000000000"), (24, "8000000000000000")]⟩]

/-- Programs put in place as if deployed long ago: loaded as the runtime loads them, then run. -/
def runCases : Array Case := #[
  ⟨0, "a read of the read-only region's first byte", #[(120, "1801000000000000000000000100000071100000000000009500000000000000")]⟩,
  ⟨0, "a read of the first byte of .text", #[(120, "1801000078000000000000000100000071100000000000009500000000000000")]⟩,
  ⟨0, "a read of the last byte of .text", #[(120, "180100000f040000000000000100000071100000000000009500000000000000")]⟩,
  ⟨0, "a read past the read-only sections", #[(120, "1801000010040000000000000100000071100000000000009500000000000000")]⟩,
  ⟨0, ".text at address 0x80, read there", #[(1144, "8000000000000000"), (24, "8000000000000000"), (120, "1801000080000000000000000100000071100000000000009500000000000000")]⟩,
  ⟨0, ".text at address 0x80, read below it", #[(1144, "8000000000000000"), (24, "8000000000000000"), (120, "1801000078000000000000000100000071100000000000009500000000000000")]⟩,
  ⟨0, ".text at an address past 4 GiB", #[(1144, "0800000001000000"), (24, "0800000001000000"), (120, "1801000000000000000000000100000071100000000000009500000000000000")]⟩,
  ⟨0, ".text ending at the length of the file", #[(1144, "5001000000000000"), (24, "5001000000000000"), (120, "1801000000000000000000000100000071100000000000009500000000000000")]⟩,
  ⟨0, ".text ending past the length of the file", #[(1144, "5801000000000000"), (24, "5801000000000000"), (120, "1801000000000000000000000100000071100000000000009500000000000000")]⟩,
  ⟨1, "v1: .rodata placed over .text", #[(74552, "2001000000000000")]⟩]

/-- `code` with the bytes `hex` at file offset `at_`. -/
def patchBytes (code : ByteArray) (at_ : Nat) (hex : String) : ByteArray :=
  let bytes := Hex.decode hex
  bytes.copySlice 0 code at_ bytes.size

/-- `code` with the eight bytes `word` (hex) at instruction `slot` of the text that begins at `start`. -/
def patch (code : ByteArray) (start slot : Nat) (word : String) : ByteArray :=
  (Hex.decode word).copySlice 0 code (start + 8 * slot) 8

/-- A buffer holding `code`, written in place (the upload itself is tested in tests/builtins.lean). -/
def bufferWith (bank : Bank.Bank) (name : String) (code : ByteArray) : Bank.Bank × ByteArray :=
  let payer := Ed25519.publicKey (key "payer")
  let buffer := key name
  let data := Wire.putU32 ByteArray.empty 1 ++ (ByteArray.empty.push 1) ++ payer ++ code
  (bank.set ⟨buffer, loader, (128 + data.size).toUInt64 * 6960, data, false⟩, buffer)

def deploy (bank0 : Bank.Bank) (label name : String) (code : ByteArray) : IO (Bank.Bank × ByteArray × ByteArray) := do
  let payer := Ed25519.publicKey (key "payer")
  let (bank, buffer) := bufferWith bank0 s!"buffer for {name}" code
  let program := Ed25519.publicKey (key name)
  let (programData, _) := Sbpf.findProgramAddress #[program] loader
  let after ← signed label bank #[key name] #[createAccount payer program 1141440 36 loader,
    tagged loader 2 (u64le code.size.toUInt64) #[ws payer, w programData, w program, w buffer, r rent, r clock, r system, rs payer]]
  return (after, program, programData)

/-- A program deployed before, with the payer as its authority, its data account `room` bytes past its header. -/
def place (bank : Bank.Bank) (name : String) (code : ByteArray) (room : Nat) : Bank.Bank × ByteArray × ByteArray :=
  let payer := Ed25519.publicKey (key "payer")
  let program := key name
  let (programData, _) := Sbpf.findProgramAddress #[program] loader
  let data := Wire.putU64 (Wire.putU32 ByteArray.empty 3) 0 ++ (ByteArray.empty.push 1) ++ payer ++ code
  let data := Sbpf.zeros data (45 + room - data.size)
  let bank := bank.set ⟨programData, loader, 1000000000, data, false⟩
  (bank.set ⟨program, loader, 1141440, Wire.putU32 ByteArray.empty 2 ++ programData, true⟩, program, programData)

def main : IO Unit := do
  let payer := Ed25519.publicKey (key "payer")
  let alice := Ed25519.publicKey (key "alice")
  let blockhash := address "CmpNeggWJ4JaWJeJ8YKN1Zypmk7uvQq3PECGUCAEMbky"
  let mut bank := (Bank.create ⟨0, 0, 0, 0, 0⟩).withBlockhash blockhash
  bank := bank.set ⟨payer, system, 1000000000000, ByteArray.empty, false⟩
  bank := bank.set ⟨alice, system, 2000000000, ByteArray.empty, false⟩
  IO.println s!"blockhash {Base58.encode blockhash}"
  let mut codes : Array ByteArray := Array.emptyWithCapacity 4
  for file in #["tests/programs/counter.so", "tests/programs/sysvar_probe_v1.so", "tests/programs/sysvar_probe_v2.so",
      "tests/programs/sysvar_probe_v3.so"] do
    codes := codes.push (← IO.FS.readBinFile file)
  let mut n := 0
  for c in cases do
    let mut code := codes[c.file]!
    for change in c.changes do
      code := patch code textAt[c.file]! change.1 change.2
    let deployed ← deploy bank s!"deploy {c.what}" s!"program {n}" code
    bank := deployed.1
    n := n + 1
  -- an upgrade is checked the same way
  let deployed ← deploy bank "deploy counter.so as it is" "the upgraded program" codes[0]!
  let program := deployed.2.1
  let programData := deployed.2.2
  bank := deployed.1.withClock ⟨2, 0, 0, 0, 0⟩
  let (withBuffer, buffer) := bufferWith bank "a bad upgrade" (patch codes[0]! textAt[0]! 0 "0600000000000000")
  bank ← signed "upgrade it to an opcode that is no instruction" withBuffer (Array.emptyWithCapacity 0) #[tagged loader 3 ByteArray.empty
    #[w programData, w program, w buffer, w payer, r rent, r clock, rs payer]]
  showAccount bank "program data" programData
  let mut f := 0
  for c in fileCases do
    let mut code := codes[c.file]!
    for change in c.changes do
      code := patchBytes code change.1 change.2
    let deployed ← deploy bank s!"deploy {c.what}" s!"file program {f}" code
    bank := deployed.1
    f := f + 1
  -- programs put in place as if deployed long ago: loaded as the runtime loads them (not as a deployment
  -- is checked), then run
  let mut m := 0
  for c in runCases do
    let mut code := codes[c.file]!
    for change in c.changes do
      code := patchBytes code change.1 change.2
    let program := key s!"run program {m}"
    let (programData, _) := Sbpf.findProgramAddress #[program] loader
    let header := Wire.putU64 (Wire.putU32 ByteArray.empty 3) 0 ++ Sbpf.zeros ByteArray.empty 33
    bank := bank.set ⟨programData, loader, 1000000000, header ++ code, false⟩
    bank := bank.set ⟨program, loader, 1141440, Wire.putU32 ByteArray.empty 2 ++ programData, true⟩
    if (Sbpf.parse code).verified.error == "" then
      IO.println s!"load {c.what}: loaded"
      bank ← signed s!"run {c.what}" bank (Array.emptyWithCapacity 0) #[⟨program, Array.emptyWithCapacity 0, ByteArray.empty⟩]
    else
      IO.println s!"load {c.what}: refused"
    m := m + 1
  -- more room for a program: at least 10 KiB at a time, by ExtendProgram only (its checked form, tag 9,
  -- was never switched on, and Agave 4 no longer knows it), and not once the program is immutable
  for step in #[("extend the program with the checked form", (9 : UInt64), (10240 : UInt64)), ("extend the program by 1 KiB", 6, 1024),
      ("extend the program by 10 KiB", 6, 10240)] do
    let what := step.1
    let tag := step.2.1
    let bytes := step.2.2
    let accounts := if tag == 9 then #[w programData, w program, rs payer, r system, ws payer]
      else #[w programData, w program, r system, ws payer]
    bank ← signed what bank (Array.emptyWithCapacity 0) #[tagged loader tag (Wire.putU32 ByteArray.empty bytes) accounts]
  bank ← signed "make the program immutable" bank (Array.emptyWithCapacity 0) #[tagged loader 4 ByteArray.empty #[w programData, rs payer]]
  bank ← signed "extend the immutable program" bank (Array.emptyWithCapacity 0) #[tagged loader 6 (Wire.putU32 ByteArray.empty 10248)
    #[w programData, w program, r system, ws payer]]
  showAccount bank "program data" programData
  -- a chain like mainnet's but with the feature that allows only sBPF v3 programs to be deployed: no other
  -- version may be deployed or upgraded to, nor an older program made immutable; extending one still works
  let fresh := (Bank.create ⟨0, 0, 0, 0, 0⟩).withBlockhash blockhash
  bank := { fresh with machine := { fresh.machine with features := Features.bit Features.v3Only } }
  bank := bank.set ⟨payer, system, 1000000000000, ByteArray.empty, false⟩
  bank := bank.set ⟨alice, system, 2000000000, ByteArray.empty, false⟩
  let names := #["counter.so", "the v1 probe", "the v2 probe", "the v3 probe"]
  for k in [0:4] do
    let deployed ← deploy bank s!"only v3: deploy {names[k]!}" s!"v3-only program {k}" codes[k]!
    bank := deployed.1
  let (b0, old0, old0Data) := place bank "an old v0 program" codes[0]! codes[3]!.size
  let (b1, _, old1Data) := place b0 "an old v1 program" codes[1]! codes[1]!.size
  let (b2, old2, old2Data) := place b1 "an old v2 program" codes[2]! codes[2]!.size
  let (b3, _, old3Data) := place b2 "an old v3 program" codes[3]! codes[3]!.size
  bank := b3.withClock ⟨2, 0, 0, 0, 0⟩
  let upgrades := #[("upgrade the old v0 program to v0", codes[0]!), ("upgrade the old v0 program to v3", codes[3]!)]
  for k in [0:2] do
    let (withBuffer, buffer) := bufferWith bank s!"v3-only upgrade {k}" upgrades[k]!.2
    bank ← signed upgrades[k]!.1 withBuffer (Array.emptyWithCapacity 0) #[tagged loader 3 ByteArray.empty
      #[w old0Data, w old0, w buffer, w payer, r rent, r clock, rs payer]]
  bank ← signed "make the old v1 program immutable" bank (Array.emptyWithCapacity 0) #[tagged loader 4 ByteArray.empty
    #[w old1Data, rs payer]]
  bank ← signed "hand the old v1 program to alice" bank (Array.emptyWithCapacity 0) #[tagged loader 4 ByteArray.empty
    #[w old1Data, rs payer, r alice]]
  bank ← signed "make the old v3 program immutable" bank (Array.emptyWithCapacity 0) #[tagged loader 4 ByteArray.empty
    #[w old3Data, rs payer]]
  bank ← signed "extend the old v2 program" bank (Array.emptyWithCapacity 0) #[tagged loader 6 (Wire.putU32 ByteArray.empty 10240)
    #[w old2Data, w old2, r system, ws payer]]
  showAccount bank "old v0 program data" old0Data
  showAccount bank "old v1 program data" old1Data
  showAccount bank "old v3 program data" old3Data
