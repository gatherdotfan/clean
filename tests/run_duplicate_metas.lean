import Solana.Sbpf

-- The compute-budget no-op records its instruction metadata without changing any accounts.
def check (first second : Sbpf.Meta) : IO Unit := do
  let m := Sbpf.Machine.create ⟨0, 0, 0, 0, 0⟩ 1000
  let accounts := #[Sbpf.programAccount Sbpf.systemProgram, Sbpf.programAccount Sbpf.computeBudgetProgram]
  let st := Sbpf.process m accounts Sbpf.computeBudgetProgram #[first, ⟨1, false, false⟩, second] ByteArray.empty
  for frame in st.trace do
    for mt in frame.metas do
      IO.println s!"{mt.index} signer={mt.signer} writable={mt.writable}"

def main : IO Unit := do
  let signer : Sbpf.Meta := ⟨0, true, false⟩
  let writable : Sbpf.Meta := ⟨0, false, true⟩
  check signer writable
  check writable signer
