import Sys
import Solana.Transaction

/-! Native storage check: two separate transactions in one buffer. An empty
instruction payload and an empty account-index vector need no private copies.
The four-byte zero v1 settings mask is the same for every such transaction. -/

private def wire (v1 : Bool) : ByteArray :=
  let key := "0123456789abcdef0123456789abcdef".toUTF8
  let sig := key ++ key
  let m : Tx.Message := ⟨false, 1, 0, 0, #[key], key,
    #[⟨0, ByteArray.empty, ByteArray.empty⟩], #[], v1, Wire.putU32 ByteArray.empty 0⟩
  let tx : Tx.Transaction := ⟨#[sig], m, m.serialize, ""⟩
  tx.serialize

private def check (v1 : Bool) : IO Unit := do
  let one := wire v1
  let pair := one ++ one
  let (a, next) := Tx.parseAt pair 0
  let (b, stop) := Tx.parseAt pair next
  if a.error != "" || b.error != "" || stop != pair.size then
    IO.println "the two transactions did not parse"
    return
  let x := a.message.instructions[0]!
  let y := b.message.instructions[0]!
  let shared := Unsafe.addr x.accounts == Unsafe.addr y.data
  let config := Unsafe.addr a.message.config == Unsafe.addr b.message.config
  IO.println s!"{if v1 then "v1" else "legacy"}: shared empty instruction fields {shared}, shared config {config}"

def main : IO Unit := do
  check false
  check true
