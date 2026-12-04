import Solana.Leader
import Solana.StatusCache

/-! The status cache a snapshot holds (`StatusCache`), as Agave 4.3.2 writes it (`serde_snapshot/status_cache.rs`)
and looks a transaction up in it (`StatusCache::get_status`): 20 bytes of the message's hash (blake3 of
"solana-tx-message-v1" and the message), from the place of the transaction's blockhash. A block received in the
first 151 blocks after a snapshot with one of those transactions is dead (`RunReplay.step`). Also the chain's
own cache as a checkpoint saves it (`processed.bin`). -/

def key (s : String) : ByteArray := Sha256.hash s.toUTF8
def u32le (v : UInt64) : ByteArray := Wire.putU32 ByteArray.empty v
def u64le (v : UInt64) : ByteArray := Wire.putU64 ByteArray.empty v
def two (a b : UInt8) : ByteArray := (ByteArray.empty.push a).push b

/-- `p` sends `n` lamports to `to` under blockhash `hash`, signed with `sig`. -/
def transfer (p to : String) (n : UInt64) (hash : ByteArray) (sig : String) : Tx.Transaction :=
  let keys := #[key p, key to, Sbpf.systemProgram]
  let m : Tx.Message := ⟨false, 1, 0, 1, keys, hash, #[⟨2, two 0 1, u32le 2 ++ u64le n⟩], #[], false, ByteArray.empty⟩
  ⟨#[key sig ++ key sig], m, m.serialize, ""⟩

def hashA : ByteArray := key "blockhash A"
def hashB : ByteArray := key "blockhash B"

def tx1 : Tx.Transaction := transfer "alice" "bob" 5 hashA "one"
def tx1again : Tx.Transaction := transfer "alice" "bob" 5 hashA "signed again"
def tx2 : Tx.Transaction := transfer "alice" "bob" 6 hashA "two"
def tx3 : Tx.Transaction := transfer "carol" "dave" 7 hashA "three"
def tx4 : Tx.Transaction := transfer "erin" "frank" 8 hashA "four"
def tx5 : Tx.Transaction := transfer "alice" "bob" 5 hashB "five"
def tx6 : Tx.Transaction := transfer "grace" "heidi" 9 hashB "six"

def sliceOf (tx : Tx.Transaction) (place : Nat) : ByteArray :=
  (StatusCache.messageHash tx.signed).extract place (place + 20)

/-- An entry: the 20 bytes and the result (`ok`, or an error's bytes after the tag 1). -/
def entry (slice : ByteArray) (err : ByteArray) : ByteArray :=
  slice ++ (if err.size == 0 then u32le 0 else u32le 1 ++ err)

def bucket (hash : ByteArray) (place : UInt64) (entries : Array ByteArray) : ByteArray := Id.run do
  let mut b := hash ++ u64le place ++ u64le entries.size.toUInt64
  for e in entries do
    b := b ++ e
  return b

def slotDelta (slot : UInt64) (root : Bool) (buckets : Array ByteArray) : ByteArray := Id.run do
  let mut b := u64le slot ++ ByteArray.empty.push (if root then 1 else 0) ++ u64le buckets.size.toUInt64
  for x in buckets do
    b := b ++ x
  return b

def fileOf (slots : Array ByteArray) : ByteArray := Id.run do
  let mut b := u64le slots.size.toUInt64
  for x in slots do
    b := b ++ x
  return b

/-- Errors as Agave writes them: InstructionError(0, Custom(7)), InstructionError(1, BorshIoError("io")),
InstructionError(2, InvalidArgument), DuplicateInstruction(3), InsufficientFundsForRent { 4 },
BlockhashNotFound, ProgramExecutionTemporarilyRestricted { 5 }, CommitCancelled. -/
def errCustom : ByteArray := u32le 8 ++ ByteArray.empty.push 0 ++ u32le 25 ++ u32le 7
def errBorsh : ByteArray := u32le 8 ++ ByteArray.empty.push 1 ++ u32le 44 ++ u64le 2 ++ "io".toUTF8
def errPlainInstruction : ByteArray := u32le 8 ++ ByteArray.empty.push 2 ++ u32le 1
def errDuplicate : ByteArray := u32le 30 ++ ByteArray.empty.push 3
def errRent : ByteArray := u32le 31 ++ ByteArray.empty.push 4
def errBlockhash : ByteArray := u32le 7
def errRestricted : ByteArray := u32le 35 ++ ByteArray.empty.push 5
def errCancelled : ByteArray := u32le 38

/-- The snapshot: slot 10 (a root) holds tx1 under A at place 3 (and a signature's 20 bytes, as an RPC node keeps
them), tx2 failed; slot 11 (a root) holds tx5 under B at place 0, and more under A, written at place 5, which Agave
does not look at (A's place is 3, the first); slot 12 is not a root, and holds tx3 under A. -/
def snapshot : ByteArray := fileOf #[
  slotDelta 10 true #[bucket hashA 3 #[entry (sliceOf tx1 3) ByteArray.empty, entry (key "a signature" |>.extract 0 20) ByteArray.empty,
    entry (sliceOf tx2 3) errCustom, entry (key "x" |>.extract 0 20) errBorsh, entry (key "y" |>.extract 0 20) errPlainInstruction,
    entry (key "z" |>.extract 0 20) errDuplicate, entry (key "w" |>.extract 0 20) errRent, entry (key "v" |>.extract 0 20) errBlockhash,
    entry (key "u" |>.extract 0 20) errRestricted, entry (key "t" |>.extract 0 20) errCancelled]],
  slotDelta 11 true #[bucket hashB 0 #[entry (sliceOf tx5 0) ByteArray.empty], bucket hashA 5 #[entry (sliceOf tx4 5) ByteArray.empty]],
  slotDelta 12 false #[bucket hashA 3 #[entry (sliceOf tx3 3) ByteArray.empty]]]

def same (a b : Array (Array UInt64)) : Bool := Id.run do
  if a.size != b.size then
    return false
  for h : i in [0:a.size] do
    let x := a[i]
    let y := if hy : i < b.size then b[i] else #[]
    if x.size != y.size then
      return false
    for hj : j in [0:x.size] do
      if x[j] != (if hk : j < y.size then y[j] else 0) then
        return false
  return true

def ask (c : StatusCache.Cache) (name : String) (tx : Tx.Transaction) : IO Unit :=
  IO.println s!"{name}: {if StatusCache.has c tx.message.blockhash (StatusCache.messageHash tx.signed) then "processed before the snapshot" else "not found"}"

def parsed (name : String) (file : ByteArray) : IO Unit := do
  let (wrong, c) := StatusCache.parse file
  let (keys, hashes) := StatusCache.size c
  IO.println s!"{name}: {if wrong == "" then s!"read, {keys} keys under {hashes} blockhashes" else wrong}"

def main : IO Unit := do
  IO.println s!"message hash of tx1: {Hex.encode (StatusCache.messageHash tx1.signed)}"
  let (wrong, c) := StatusCache.parse snapshot
  IO.println s!"snapshot ({snapshot.size} bytes): {if wrong == "" then "read" else wrong}"
  let (keys, hashes) := StatusCache.size c
  IO.println s!"{keys} keys under {hashes} blockhashes (slot 12 is not a root)"
  ask c "tx1, processed in slot 10" tx1
  ask c "tx1 signed again (the same message)" tx1again
  ask c "tx2, failed in slot 10 (charged: kept)" tx2
  ask c "tx3, only in slot 12, not a root" tx3
  ask c "tx4, under A at place 5 (A's place is 3)" tx4
  ask c "tx5, under B" tx5
  ask c "tx6, under B, never processed" tx6
  ask c "tx1's message under B (another message)" (transfer "alice" "bob" 5 hashB "one")
  ask StatusCache.empty "tx1, with no snapshot cache" tx1
  -- files that are not one
  parsed "empty" ByteArray.empty
  parsed "no slots" (u64le 0)
  parsed "cut short by a byte" (snapshot.extract 0 (snapshot.size - 1))
  parsed "a byte after it" (snapshot.push 0)
  parsed "a root flag of 2" (fileOf #[u64le 1 ++ ByteArray.empty.push 2 ++ u64le 0])
  parsed "a result of 2" (fileOf #[slotDelta 1 true #[hashA ++ u64le 0 ++ u64le 1 ++ (key "k" |>.extract 0 20) ++ u32le 2]])
  parsed "an error of 39" (fileOf #[slotDelta 1 true #[bucket hashA 0 #[entry (key "k" |>.extract 0 20) (u32le 39)]]])
  parsed "an instruction error of 54" (fileOf #[slotDelta 1 true #[bucket hashA 0 #[entry (key "k" |>.extract 0 20) (u32le 8 ++ ByteArray.empty.push 0 ++ u32le 54)]]])
  parsed "a BorshIoError longer than the file" (fileOf #[slotDelta 1 true #[bucket hashA 0 #[entry (key "k" |>.extract 0 20) (u32le 8 ++ ByteArray.empty.push 0 ++ u32le 44 ++ u64le 1000)]]])
  parsed "a million slots" (u64le 1000000)
  parsed "a slot of a million blockhashes" (u64le 1 ++ u64le 1 ++ ByteArray.empty.push 1 ++ u64le 1000000)
  parsed "a blockhash of a million keys" (fileOf #[u64le 1 ++ ByteArray.empty.push 1 ++ u64le 1 ++ hashA ++ u64le 0 ++ u64le 1000000])
  -- the chain's own, as a checkpoint saves it
  let own : Array (Array UInt64) := #[#[1, 2, 3, 4], #[], #[5, 6]]
  let saved := StatusCache.save own
  let (w1, back) := StatusCache.load saved
  IO.println s!"processed.bin ({saved.size} bytes): {if w1 == "" then s!"{back.size} blocks, {if same back own then "as saved" else "not as saved"}" else w1}"
  let (w2, _) := StatusCache.load (saved.extract 0 (saved.size - 8))
  IO.println s!"processed.bin cut short: {w2}"
  let (w3, _) := StatusCache.load (saved.push 0)
  IO.println s!"processed.bin with a byte after it: {w3}"
  let (w4, _) := StatusCache.load (u64le 152)
  IO.println s!"processed.bin of 152 blocks: {w4}"
  let (w5, _) := StatusCache.load (u64le 1 ++ u64le 3 ++ u64le 1 ++ u64le 2 ++ u64le 3)
  IO.println s!"processed.bin with an odd count of words: {w5}"
  let (w6, _) := StatusCache.load ByteArray.empty
  IO.println s!"processed.bin empty: {w6}"
