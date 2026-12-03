import Solana.Leader

/-! A block another leader made is dead to Agave if a transaction in it cannot be committed: Agave's replay runs
each transaction as a batch of its own (`execute_batch`), and a transaction whose processing gives an error, not
a result, fails the batch and the block. Before, a received block was executed whatever it held, and a
transaction this client did not charge was passed over, as a leader passes over one it may not include.
(`Leader.received`; Agave 4.3.2: `runtime/src/transaction_execution.rs`, `svm/src/transaction_processor.rs`,
`ledger/src/blockstore_processor.rs`.)

* More accounts than a transaction may lock (64, or 128 with `increase_tx_account_lock_limit`): TooManyAccountLocks.
* Not charged: no such recent blockhash and no valid durable nonce, a compute budget asked for wrongly, an account
  named twice, a fee payer that cannot pay. Dead.
* Except, with `relax_fee_payer_constraint` (SIMD-0290): a transaction naming a recent blockhash whose fee payer
  cannot pay is a no-op, committed: no account changes, no fee, but its signatures count, it goes in the status
  cache, and it costs its whole compute-unit limit and loaded-data limit. A durable nonce's is still dead.
* Charged (run, failed or not, or only its fee taken): committed. -/

def seed (s : String) : ByteArray := Sha256.hash s.toUTF8
def key (s : String) : ByteArray := Ed25519.publicKey (seed s)
def u32le (v : UInt64) : ByteArray := Wire.putU32 ByteArray.empty v
def u64le (v : UInt64) : ByteArray := Wire.putU64 ByteArray.empty v
def two (a b : UInt8) : ByteArray := (ByteArray.empty.push a).push b
def system : ByteArray := Sbpf.systemProgram
def blockhash : ByteArray := Sha256.hash "a recent blockhash".toUTF8

/-- A transaction over `keys` (the first signs and pays; then `writable` more writable keys, then read-only
ones), with `ixs`, naming `hash`; its signature is not checked here. -/
def txOf (keys : Array ByteArray) (writable : Nat) (ixs : Array Tx.Compiled) (hash : ByteArray) : Tx.Transaction :=
  let m : Tx.Message := ⟨false, 1, 0, keys.size - 1 - writable, keys, hash, ixs, #[], false, ByteArray.empty⟩
  ⟨#[seed "sig" ++ seed "sig"], m, m.serialize, ""⟩

/-- `p` sends `n` lamports to `to`, naming `hash`. -/
def transferAt (p to : String) (n : UInt64) (hash : ByteArray) : Tx.Transaction :=
  txOf #[key p, key to, system] 1 #[⟨2, two 0 1, u32le 2 ++ u64le n⟩] hash

def transfer (p to : String) (n : UInt64) : Tx.Transaction := transferAt p to n blockhash

def bank : Bank.Bank :=
  ((((Bank.create ⟨5, 0, 0, 0, 0⟩).withBlockhash blockhash)
    |>.set ⟨key "alice", system, 5000000000, ByteArray.empty, false⟩)
    |>.set ⟨key "poor", system, 1, ByteArray.empty, false⟩)
    |>.set ⟨key "owned", key "some program", 5000000000, ByteArray.empty, false⟩

def relax : UInt64 := Features.bit Features.relaxFeePayer
def more : UInt64 := Features.bit Features.moreAccountLocks

/-- How replay of a received block takes `tx`, run on `bank`, with `features`. -/
def judge (label : String) (tx : Tx.Transaction) (features : UInt64) : String :=
  let r := bank.process tx false
  let known := tx.message.blockhash == blockhash
  let (dead, noop) := Leader.received features known tx.message.keys.size r.charged r.error
  let what := if dead != "" then s!"DEAD: {dead}"
    else if noop then s!"a no-op, committed; it costs {Leader.executedCost tx r.limit r.loaded} ({r.limit} units, {r.loaded} bytes loaded, at its limits)"
    else s!"committed{if r.error == "" then "" else s!", failed: {r.error}"}"
  s!"{label}: {what}"

/-- Each kind of transaction, as replay of a received block takes it with `features`. -/
def kinds (label : String) (features : UInt64) : IO Unit := do
  IO.println s!"-- {label}"
  IO.println (judge "a transfer" (transfer "alice" "bob" 1000000000) features)
  IO.println (judge "a transfer of more than alice has (fails, its fee taken)" (transfer "alice" "bob" 9000000000) features)
  IO.println (judge "a program that does not exist (its fee taken)" (txOf #[key "alice", key "nowhere"] 0 #[⟨1, ByteArray.empty, ByteArray.empty⟩] blockhash) features)
  IO.println (judge "a blockhash that is not recent" (transferAt "alice" "bob" 1000000000 (Sha256.hash "old".toUTF8)) features)
  IO.println (judge "a fee payer that does not exist" (transfer "nobody" "bob" 1000000000) features)
  IO.println (judge "a fee payer that cannot pay" (transfer "poor" "bob" 1000000000) features)
  IO.println (judge "a fee payer a program owns" (transfer "owned" "bob" 1000000000) features)
  IO.println (judge "an account named twice" (txOf #[key "alice", key "bob", key "bob", system] 2 #[⟨3, two 0 1, u32le 2 ++ u64le 1000000000⟩] blockhash) features)
  let budget := Sbpf.computeBudgetProgram
  IO.println (judge "a compute budget asked twice" (txOf #[key "alice", budget] 0
    #[⟨1, ByteArray.empty, (ByteArray.empty.push 2) ++ u32le 1000⟩, ⟨1, ByteArray.empty, (ByteArray.empty.push 2) ++ u32le 2000⟩] blockhash) features)

/-- A transfer naming `n` accounts in all (the rest read-only, and not there). -/
def many (n : Nat) : Tx.Transaction := Id.run do
  let mut keys : Array ByteArray := #[key "alice", key "bob", system]
  for i in [0:n - 3] do
    keys := keys.push (key s!"reader {i}")
  return txOf keys 1 #[⟨2, two 0 1, u32le 2 ++ u64le 1000000000⟩] blockhash

def main : IO Unit := do
  kinds "without relax_fee_payer_constraint" 0
  kinds "with it" relax
  -- a durable nonce's transaction whose fee payer cannot pay is never a no-op
  IO.println s!"a durable nonce's, its fee payer unable to pay, with relax_fee_payer_constraint: {(Leader.received relax false 3 false "InsufficientFundsForFee").1}"
  -- the accounts a transaction may lock
  IO.println (judge "64 accounts" (many 64) 0)
  IO.println (judge "65 accounts" (many 65) 0)
  IO.println (judge "65 accounts, with increase_tx_account_lock_limit" (many 65) more)
  IO.println (judge "129 accounts, with increase_tx_account_lock_limit" (many 129) more)
  -- the errors a fee payer's validation gives, and others
  let errors := #["AccountNotFound", "InvalidAccountForFee", "InsufficientFundsForFee",
    "InsufficientFundsForRent { account_index: 0 }", "BlockhashNotFound", "AccountLoadedTwice", "AlreadyProcessed"]
  let mut line := ""
  for e in errors do
    line := line ++ s!" {e}:{Leader.feePayerError e}"
  IO.println s!"a fee payer's:{line}"
