import Solana.Bank

/-! The accounts of the programs that are part of the runtime, as a bank with nothing stored shows them: each
exists, is owned by the native loader and is executable. A built-in program's account holds its name
(`add_builtin_account`, runtime/src/bank.rs:6838-6847 in Agave 4.4.1; the names as genesis wrote them, Agave
3.1's `BUILTINS`), a precompile's nothing (`add_precompiled_account`, runtime/src/bank.rs:3469-3479). The
bank used to show the secp256k1 and secp256r1 precompiles, the vote program and the ZK ElGamal proof
program, all of which it runs, as accounts that do not exist, and the Ed25519 precompile's account holding the
15 bytes of its name. -/

def showAccount (bank : Bank.Bank) (name : String) (key : ByteArray) : IO Unit := do
  let a := bank.get key
  let data := if a.data.size == 0 then "none" else s!"\"{String.fromUTF8! a.data}\""
  IO.println s!"{name}: {a.lamports} lamports, owner native loader {a.owner == Sbpf.nativeLoader}, executable {a.executable}, data {data}"

def main : IO Unit := do
  let bank := Bank.create ⟨5, 0, 0, 0, 0⟩
  showAccount bank "system" Sbpf.systemProgram
  showAccount bank "compute budget" Sbpf.computeBudgetProgram
  showAccount bank "upgradeable loader" Sbpf.loaderId
  showAccount bank "ed25519" Bank.ed25519Program
  showAccount bank "secp256k1" Bank.secp256k1Program
  showAccount bank "secp256r1" Bank.secp256r1Program
  showAccount bank "vote" Bank.voteProgram
  showAccount bank "zk elgamal proof" Sbpf.zkProofProgram
