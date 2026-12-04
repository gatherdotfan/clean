import Solana.Leader

/-! What makes a block another leader made dead to Agave, which then never votes on it, before this node
votes on it (`RunReplay.step` returns the reason as the block's error, and the vote service is told the
block is not valid). Before, these were only a leader's rules (`Options.choose`): a received block was
executed whatever it held.

* A transaction processed before: repeated in the block, or in one of the last 151 blocks on the chain
  (Agave's status cache, by the message's hash: the same message with other signatures is the same; one
  with a durable nonce is kept too) — `Leader.repeated`.
* The block's cost limits, as Agave 4.3.2 counts the transactions processed — `Leader.Tracker`. -/

def key (s : String) : ByteArray := Sha256.hash s.toUTF8
def u32le (v : UInt64) : ByteArray := Wire.putU32 ByteArray.empty v
def u64le (v : UInt64) : ByteArray := Wire.putU64 ByteArray.empty v
def system : ByteArray := Sbpf.systemProgram
def blockhash : ByteArray := key "a recent blockhash"

/-- A transaction of payer `p` with `instructions` over `keys` (the payer first, signing and writable; then
`writable` more writable keys, then read-only ones), signed with `sig`. -/
def txOf (keys : Array ByteArray) (writable : Nat) (ixs : Array Tx.Compiled) (sig : String) (hash : ByteArray) : Tx.Transaction :=
  let m : Tx.Message := ⟨false, 1, 0, keys.size - 1 - writable, keys, hash, ixs, #[], false, ByteArray.empty⟩
  ⟨#[key sig ++ key sig], m, m.serialize, ""⟩

def two (a b : UInt8) : ByteArray := (ByteArray.empty.push a).push b

/-- `p` sends `n` lamports to `to`: two accounts written. -/
def transferSigned (p to : String) (n : UInt64) (sig : String) : Tx.Transaction :=
  txOf #[key p, key to, system] 1 #[⟨2, two 0 1, u32le 2 ++ u64le n⟩] sig blockhash

def transfer (p to : String) (n : UInt64) : Tx.Transaction := transferSigned p to n (p ++ to)

/-- `p` creates `to` with `space` bytes. -/
def create (p to : String) (space : UInt64) : Tx.Transaction :=
  txOf #[key p, key to, system] 1 #[⟨2, two 0 1, u32le 0 ++ u64le 1000000 ++ u64le space ++ key "owner"⟩] (p ++ to) blockhash

def keysOf (txs : Array Tx.Transaction) : Array (UInt64 × UInt64) := Id.run do
  let mut out : Array (UInt64 × UInt64) := Array.emptyWithCapacity txs.size
  for tx in txs do
    out := out.push (Leader.keys tx)
  return out

def first (txs : Array Tx.Transaction) (n : Nat) : Array Tx.Transaction := Id.run do
  let mut out : Array Tx.Transaction := Array.emptyWithCapacity n
  for h : i in [0:min n txs.size] do
    have : i < txs.size := Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _)
    out := out.push txs[i]
  return out

def mainnet : Leader.Limits := Leader.limitsAt (SlotTime.at_ SlotTime.mainnet 480000000)

def say (s : String) : String := if s == "" then "passes" else s!"DEAD: {s}"

/-- A block's transactions, each having run `units` and loaded 4,096 bytes, against `limits`. -/
def costs (txs : Array Tx.Transaction) (units : UInt64) (limits : Leader.Limits) : String := Id.run do
  let mut t := Leader.Tracker.empty
  for h : i in [0:txs.size] do
    let tx := txs[i]
    let (next, why) := t.add limits (Leader.executedCost tx units 4096) (Leader.allocatedBy tx) (Leader.writableKeys tx tx.message.keys)
    if why != "" then
      return s!"transaction {i}: {why}"
    t := next
  return s!"passes: {t.total} units, {t.allocated} bytes created, {t.accounts.size} accounts written"

def main : IO Unit := do
  -- the limits, as the slot-time regimes bring them (mainnet's)
  for r in SlotTime.mainnet do
    let l := Leader.limitsAt r
    IO.println s!"from slot {r.from_} ({r.ns / 1000000} ms): {l.block} units a block, {l.account} an account, {l.allocated} bytes created"
  -- what a transaction costs once run
  let t := transfer "alice" "bob" 5
  IO.println s!"a transfer that ran 150 units and loaded 4,096 bytes costs {Leader.executedCost t 150 4096} (720 + 2 × 300 + 12 / 4 + 150 + 8)"
  IO.println s!"accounts it writes: {(Leader.writableKeys t t.message.keys).size} (the system program, asked read-only, is not)"
  let asked := txOf #[key "alice", key "bob", system] 2 #[⟨2, two 0 1, u32le 2 ++ u64le 5⟩] "x" blockhash
  IO.println s!"the same with the system program asked writable: {(Leader.writableKeys asked asked.message.keys).size} written (a program called, and reserved), cost {Leader.executedCost asked 150 4096} (the request counts)"
  IO.println s!"bytes created: CreateAccount of 165: {Leader.allocatedBy (create "a" "b" 165)}; of 10 MiB + 1: {Leader.allocatedBy (create "a" "b" 10485761)}; a transfer: {Leader.allocatedBy t}"
  -- a normal block
  let normal := #[transfer "alice" "bob" 5, transfer "carol" "dave" 7, create "erin" "frank" 165]
  IO.println s!"a normal block: {say (Leader.repeated #[] (keysOf normal))}; costs {costs normal 150 mainnet}"
  -- a transaction repeated in the block, and the same message signed otherwise
  let twice := #[transfer "alice" "bob" 5, transfer "carol" "dave" 7, transfer "alice" "bob" 5]
  IO.println s!"a transaction repeated in the block: {say (Leader.repeated #[] (keysOf twice))}"
  let resigned := #[transfer "alice" "bob" 5, transferSigned "alice" "bob" 5 "other signatures"]
  IO.println s!"its message again, with other signatures: {say (Leader.repeated #[] (keysOf resigned))}"
  -- one processed in a recent block (the status cache: two words each), among them one with a durable nonce
  let nonced := txOf #[key "nina", key "nonce", key "omar", system] 2
    #[⟨3, two 1 0, u32le 4⟩, ⟨3, two 0 2, u32le 2 ++ u64le 9⟩] "nina" (key "a nonce")
  let mut recent : Array UInt64 := Array.emptyWithCapacity 8
  for tx in #[transfer "alice" "bob" 5, nonced] do
    let (a, b) := Leader.keys tx
    recent := (recent.push a).push b
  let cache : Array (Array UInt64) := #[Array.emptyWithCapacity 0, recent, Array.emptyWithCapacity 0]
  IO.println s!"a block repeating one of a recent block: {say (Leader.repeated cache (keysOf #[transfer "carol" "dave" 7, transfer "alice" "bob" 5]))}"
  IO.println s!"a block repeating one with a durable nonce: {say (Leader.repeated cache (keysOf #[nonced]))}"
  IO.println s!"a block of others after that recent block: {say (Leader.repeated cache (keysOf #[transfer "carol" "dave" 7, create "erin" "frank" 165]))}"
  -- over the cost limits (mainnet's: 50,000,000 a block, 20,000,000 an account, 50,000,000 bytes created)
  let hot := #[transfer "alice" "pool" 1, transfer "bob" "pool" 2, transfer "carol" "pool" 3]
  IO.println s!"three of 8,000,000 units writing one account: {costs hot 8000000 mainnet}"
  IO.println s!"the same under the legacy limits: {costs hot 8000000 (Leader.limitsAt SlotTime.legacy)}"
  let mut wide : Array Tx.Transaction := Array.emptyWithCapacity 8
  for i in [0:6] do
    wide := wide.push (transfer s!"payer {i}" s!"to {i}" 1)
  IO.println s!"six of 9,000,000 units, no account shared: {costs wide 9000000 mainnet}"
  IO.println s!"five of them: {costs (first wide 5) 9000000 mainnet}"
  let mut big : Array Tx.Transaction := Array.emptyWithCapacity 8
  for i in [0:5] do
    big := big.push (create s!"payer {i}" s!"new {i}" 10485760)
  IO.println s!"five accounts of 10 MiB created: {costs big 150 mainnet}"
  IO.println s!"four of them: {costs (first big 4) 150 mainnet}"
