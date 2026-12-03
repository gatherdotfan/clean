import Solana.Bank
import Encoding.Hex

/-! `Sbpf.load`, which `leansol run` and `leansol tx` load their programs with, refuses what the verifier
refuses, as the runtime does for a deployed program (`Program.verified` in `Bank.withPrograms`): the same
programs as tests/verifier.lean, counter.so with an instruction replaced. `Sbpf.loadUnverified`, for tests
that run arbitrary instructions on purpose, does not check. -/

/-- `code` with the eight bytes `word` (hex) at instruction `slot` of the text that begins at `start`. -/
def patch (code : ByteArray) (start slot : Nat) (word : String) : ByteArray :=
  (Hex.decode word).copySlice 0 code (start + 8 * slot) 8

def main : IO Unit := do
  let counter ← IO.FS.readBinFile "tests/programs/counter.so"
  let cases : Array (String × ByteArray) := #[
    ("counter.so as it is", counter),
    ("a move into r10", patch counter 120 0 "bf0a000000000000"),
    ("an opcode that is no instruction", patch counter 120 0 "0600000000000000"),
    ("a call through register 10", patch counter 120 0 "8d0000000a000000")]
  for c in cases do
    let loaded := Sbpf.load c.2
    let deployed := (Sbpf.parse c.2).verified
    let raw := Sbpf.loadUnverified c.2
    let said := if loaded.error == "" then "loaded" else s!"refused ({loaded.error})"
    IO.println s!"{c.1}: {said}; as a deployed program: {loaded.error == deployed.error}; unchecked: {if raw.error == "" then "loaded" else "refused"}"
