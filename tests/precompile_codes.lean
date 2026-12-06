import Solana.Bank

/-! What the signature checkers of `leansol replay` work out for the signature-checking programs'
instructions (`Bank.precompileCodes`), how they send it (`Bank.codesAnswer`) and how the executor takes it
in (`Bank.takeCodes`), and that a transaction run with it (`Bank.processGiven`) comes out exactly as one run
without it (`Bank.process`, which works each out as it runs).

The transactions: an Ed25519 signature that is valid, one that is not, offsets past the end of the
instruction and naming an instruction that is not there, a signature with its top bits set, a key that is
not a point, two signatures in one instruction (both valid, then the second not), two instructions, and
garbled secp256k1 and secp256r1 instructions. Then the whole set as one block, its answer split among three
checkers, cut short, and given to transactions it was not worked out for. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

def none_ : Array Tx.Key := Array.emptyWithCapacity 0

def transfer (source dest : ByteArray) (lamports : UInt64) : Tx.Instruction :=
  ⟨Sbpf.systemProgram, #[⟨source, true, true⟩, ⟨dest, false, true⟩], Wire.putU64 (Wire.putU32 ByteArray.empty 2) lamports⟩

/-- An Ed25519 program instruction checking each `(seed, message, claimed)`: the signature the holder of
`seed` made of `message`, said to be of `claimed`. Each signature's key, signature and message follow the
offsets, in this instruction (0xFFFF). -/
def ed25519 (checks : Array (ByteArray × ByteArray × ByteArray)) : Tx.Instruction := Id.run do
  let mut data := (ByteArray.empty.push checks.size.toUInt8).push 0
  let mut body := ByteArray.empty
  let start := 2 + 14 * checks.size
  for c in checks do
    let pk := Ed25519.publicKey c.1
    let at_ := start + body.size
    let fields : Array UInt64 := #[(at_ + 32).toUInt64, 0xFFFF, at_.toUInt64, 0xFFFF, (at_ + 96).toUInt64, c.2.2.size.toUInt64, 0xFFFF]
    for f in fields do
      data := Wire.putU16 data f
    body := body ++ pk ++ Ed25519.sign c.1 pk c.2.1 ++ c.2.2
  return ⟨Bank.ed25519Program, none_, data ++ body⟩

def one (seed : ByteArray) (message claimed : String) : Tx.Instruction :=
  ed25519 #[(seed, message.toUTF8, claimed.toUTF8)]

/-- An instruction with bytes replaced: each patch an offset and the bytes to put there. -/
def patched (ix : Tx.Instruction) (patches : Array (Nat × ByteArray)) : Tx.Instruction := Id.run do
  let mut data := ix.data
  for patch in patches do
    for i in [0:patch.2.size] do
      data := data.set! (patch.1 + i) patch.2[i]!
  return ⟨ix.program, ix.accounts, data⟩

def notAPoint : ByteArray := Fast.pushZeros (ByteArray.empty.push 2) 31

def topBits : ByteArray := ByteArray.empty.push 0xFF

/-- 0xFFF0 and 5, as little-endian u16s: an offset past the end, and an instruction that is not there. -/
def farOff : ByteArray := (ByteArray.empty.push 0xF0).push 0xFF
def noSuchInstruction : ByteArray := (ByteArray.empty.push 5).push 0

def codesText (codes : Array UInt64) : String := Id.run do
  let mut s := ""
  for c in codes do
    s := s ++ (if s == "" then "" else " ") ++ (if c == Bank.noCode then "-" else toString c)
  return if s == "" then "none" else s

/-- Row `t` of a table of codes, or none. -/
def row (table : Array (Array UInt64)) (t : Nat) : Array UInt64 :=
  if h : t < table.size then table[t] else Array.emptyWithCapacity 0

/-- Transaction `t`, or a failed one. -/
def row' (txs : Array Tx.Transaction) (t : Nat) : Tx.Transaction :=
  if h : t < txs.size then txs[t] else Tx.failed ""

def sameCodes (a b : Array UInt64) : Bool := Id.run do
  if a.size != b.size then
    return false
  for h : k in [0:a.size] do
    have : k < a.size := h.upper
    if a[k] != b[k]! then
      return false
  return true

def sign (bank : Bank.Bank) (instructions : Array Tx.Instruction) : Tx.Transaction :=
  Tx.parse (Tx.sign (Tx.compile (Ed25519.publicKey (key "payer")) instructions bank.blockhash) #[key "payer"]).serialize

/-- Do two receipts say the same: the outcome, the fee, the units and the payer's balance after? -/
def same (a b : Bank.Receipt) : Bool :=
  let payer := Ed25519.publicKey (key "payer")
  a.error == b.error && a.charged == b.charged && a.fee == b.fee && a.units == b.units
    && (a.bank.get payer).lamports == (b.bank.get payer).lamports

def main : IO Unit := do
  let payer := Ed25519.publicKey (key "payer")
  let alice := Ed25519.publicKey (key "alice")
  let blockhash := Base58.decode "CmpNeggWJ4JaWJeJ8YKN1Zypmk7uvQq3PECGUCAEMbky"
  let mut bank := (Bank.create ⟨0, 0, 0, 0, 0⟩).withBlockhash blockhash
  bank := bank.set ⟨payer, Sbpf.systemProgram, 10000000000, ByteArray.empty, false⟩
  bank := bank.set ⟨alice, Sbpf.systemProgram, 2000000000, ByteArray.empty, false⟩
  let signed := one (key "alice") "hello" "hello"
  let cases : Array (String × Array Tx.Instruction) := #[
    ("valid", #[signed, transfer payer alice 9]),
    ("not of the message claimed", #[one (key "alice") "hello" "jello", transfer payer alice 9]),
    ("signature offset past the end", #[patched signed #[(2, farOff)], transfer payer alice 9]),
    ("message offset past the end", #[patched signed #[(10, farOff)], transfer payer alice 9]),
    ("an instruction that is not there", #[patched signed #[(4, noSuchInstruction)], transfer payer alice 9]),
    ("top bits of the signature set", #[patched signed #[(111, topBits)], transfer payer alice 9]),
    ("a key that is not a point", #[patched signed #[(16, notAPoint)], transfer payer alice 9]),
    ("two signatures, both valid", #[ed25519 #[(key "alice", "one".toUTF8, "one".toUTF8), (key "bob", "two".toUTF8, "two".toUTF8)]]),
    ("two signatures, the second not", #[ed25519 #[(key "alice", "one".toUTF8, "one".toUTF8), (key "bob", "two".toUTF8, "too".toUTF8)]]),
    ("two instructions, the second not", #[signed, transfer payer alice 9, one (key "bob") "x" "y"]),
    ("no signature-checking instruction", #[transfer payer alice 9]),
    ("a garbled secp256k1 instruction", #[⟨Bank.secp256k1Program, none_, (ByteArray.empty.push 1).push 7⟩]),
    ("a garbled secp256r1 instruction", #[⟨Bank.secp256r1Program, none_, (ByteArray.empty.push 1).push 0⟩])]
  let mut txs : Array Tx.Transaction := Array.emptyWithCapacity cases.size
  for c in cases do
    txs := txs.push (sign bank c.2)
  -- each alone: what the checkers work out, and the transaction run with it and without
  for h : i in [0:cases.size] do
    have : i < cases.size := h.upper
    let tx := if ht : i < txs.size then txs[i] else Tx.failed ""
    let alone := bank.process tx true
    let table := Bank.takeCodes #[Array.emptyWithCapacity 0] #[tx] (Bank.codesAnswer #[tx] 0 1)
    let withCodes := bank.processGiven tx true (row table 0)
    IO.println s!"{cases[i].1}: {if alone.error == "" then "success" else alone.error}; codes {codesText (Bank.precompileCodes tx)}; given {codesText (row table 0)}; {if same alone withCodes then "the same" else "DIFFERENT"}"
  -- the set as one block, among three checkers: each transaction's codes from whichever had it
  let empty : Array (Array UInt64) := Array.replicate txs.size (Array.emptyWithCapacity 0)
  let mut table := empty
  for share in [0:3] do
    table := Bank.takeCodes table txs (Bank.codesAnswer txs share 3)
  let mut agree := 0
  let mut sameRuns := 0
  for h : t in [0:txs.size] do
    have : t < txs.size := h.upper
    if sameCodes (row table t) (Bank.precompileCodes txs[t]) then
      agree := agree + 1
    if same (bank.process txs[t] true) (bank.processGiven txs[t] true (row table t)) then
      sameRuns := sameRuns + 1
  IO.println s!"one block, three checkers: {agree} of {txs.size} given what is worked out here, {sameRuns} run the same"
  -- an answer cut short: what it gives up to where it stops is taken, the rest worked out as they run
  let whole := Bank.codesAnswer txs 0 1
  for cut in #[1, 9, 24, 100] do
    let short := Bank.takeCodes empty txs (whole.extract 0 (whole.size - cut))
    let mut taken := 0
    let mut runs := 0
    for h : t in [0:txs.size] do
      have : t < txs.size := h.upper
      if (row short t).size != 0 then
        taken := taken + 1
      if same (bank.process txs[t] true) (bank.processGiven txs[t] true (row short t)) then
        runs := runs + 1
    IO.println s!"the answer less its last {cut} bytes: {taken} transactions given codes, {runs} of {txs.size} run the same"
  -- an answer for other transactions (another block's, each in the place of the one before it): nothing is
  -- taken from it
  let mut others : Array Tx.Transaction := Array.emptyWithCapacity txs.size
  for h : t in [0:txs.size] do
    others := others.push (row' txs ((t + 1) % txs.size))
  let wrong := Bank.takeCodes empty txs (Bank.codesAnswer others 0 1)
  let mut takenWrong := 0
  for row in wrong do
    if row.size != 0 then
      takenWrong := takenWrong + 1
  IO.println s!"an answer worked out for other transactions: {takenWrong} transactions given codes"
  -- (what is given is what counts: a code of 0 given for the signature that does not verify passes it)
  let bad := if h : 1 < txs.size then txs[1] else Tx.failed ""
  let forged := bank.processGiven bad true #[0, Bank.noCode]
  IO.println s!"given 0 for the signature that does not verify: {if forged.error == "" then "success" else forged.error}"
