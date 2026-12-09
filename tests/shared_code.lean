import Solana.Bank
import Sys

/-! Machine code shared by processes (`replay --shared-code`: `Fast.codeShare`, `Sbpf.Program.translatedAs`,
`Sbpf.Program.extendShared`). The memory for it is made here before any process is forked, as `replay` makes
it before it forks its workers; every process forked after it then finds a program's code where the first to
need it made it, and adds to it as the program's parts first run in each.

1. Six processes run token transactions (SPL Token's instruction set, which both token programs here have)
   through the same two programs at once, so that they make and add to the same code together: each must end
   as the interpreter ends, account by account. (One that finds a program's code being made by another for
   longer than it waits makes its own, which is as right.)
2. That code is then found here, shared and already holding what they translated, and is not given back.
3. Twenty times, a process making a program's code (of a version of its own each time) is killed with SIGKILL
   at a different moment: before it took the directory's entry, while it made the code's start, while it
   added a run. The next process to run that program must run it as the interpreter does, and not wait for
   the one killed (nothing here waits for another process: a process that finds an entry being made makes
   code of its own).
4. Once the shared code made passes what new programs may bring (`Jit.sharedMostOf`, set here just above what
   is made so far), a version met after has code of its own in each process, while one shared before is still
   found shared; each runs as the interpreter does.

Native only: under the official toolchain there is no machine code, and it forks and kills processes. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

def le64 (v : UInt64) : ByteArray := Wire.putU64 (ByteArray.emptyWithCapacity 8) v

def zeroBytes (n : Nat) : ByteArray := Sbpf.zeros ByteArray.empty n

/-- A token program's transactions on accounts of their own (`tag`): a mint, two token accounts, tokens
minted to the first and sent to the second. The outcomes, units and accounts as they left them, as one string. -/
def tokenRun (m : Sbpf.Machine) (id : ByteArray) (tag : String) : String := Id.run do
  let owner := key s!"{tag} owner"
  let mut accounts : Array Sbpf.Account := #[
    ⟨key s!"{tag} mint", id, 10000000, zeroBytes 82, false⟩,
    ⟨key s!"{tag} a", id, 10000000, zeroBytes 165, false⟩,
    ⟨key s!"{tag} b", id, 10000000, zeroBytes 165, false⟩,
    ⟨owner, Sbpf.systemProgram, 5000000000, ByteArray.empty, false⟩,
    Sbpf.programAccount id]
  let mut out := ""
  let steps : Array (Array Sbpf.Meta × ByteArray) := #[
    (#[⟨0, false, true⟩], ((ByteArray.empty.push 20).push 6) ++ owner ++ (ByteArray.empty.push 0)),
    (#[⟨1, false, true⟩, ⟨0, false, false⟩], (ByteArray.empty.push 18) ++ owner),
    (#[⟨2, false, true⟩, ⟨0, false, false⟩], (ByteArray.empty.push 18) ++ owner),
    (#[⟨0, false, true⟩, ⟨1, false, true⟩, ⟨3, true, false⟩], (ByteArray.empty.push 7) ++ le64 2000000),
    (#[⟨1, false, true⟩, ⟨2, false, true⟩, ⟨3, true, false⟩], (ByteArray.empty.push 3) ++ le64 750000)]
  for step in steps do
    let st := Sbpf.process m accounts id step.1 step.2
    out := out ++ s!"{Sbpf.outcome st} {st.units};"
    if st.status == 0 then
      accounts := st.accounts
  for a in accounts do
    out := out ++ s!"{a.lamports}:{Base58.encode (Sha256.hash a.data)};"
  return out

/-- The program in `image` as registered at `id` from slot `since`. -/
def program (image : ByteArray) (since : UInt64) : Sbpf.Program := { (Sbpf.parse image).verified with since := since }

/-- What the interpreter alone makes of `tag`'s transactions. -/
def interpreted (image : ByteArray) (id : ByteArray) (since : UInt64) (tag : String) : String :=
  let p := { program image since with uses := Sbpf.settled }
  tokenRun ((Sbpf.Machine.create ⟨1000, 0, 0, 0, 0⟩ 200000).add id p) id tag

/-- The program registered at `id` from `since`, with its machine code shared (`translatedAs`). -/
def shared (image : ByteArray) (id : ByteArray) (since : UInt64) : Sbpf.Program := (program image since).translatedAs id

/-- What `p`'s machine code (and the interpreter, where there is none yet) makes of `tag`'s transactions. -/
def translatedRun (p : Sbpf.Program) (id : ByteArray) (tag : String) : String :=
  tokenRun ((Sbpf.Machine.create ⟨1000, 0, 0, 0, 0⟩ 200000).add id p) id tag

/-- Waits for child `pid`: how it ended (0: it exited with 0). -/
def waitFor (pid : UInt64) : IO UInt64 := do
  let st := Sys.scratch 8
  Mem.store64 (Unsafe.addr st + 24) 0xFFFF
  let _ ← Sys.syscall 61 pid (Unsafe.addr st + 24) 0 0 0 0
  return (← Mem.load32 (Unsafe.addr st + 24))

def programs : Array String := #["spl_token_2022-10.0.0", "pinocchio_token_program"]

def main : IO Unit := do
  let dir := Fast.codeShare Jit.sharedEntries
  IO.println s!"the memory for machine code made to be shared: {dir != 0}"
  let mut images : Array ByteArray := Array.emptyWithCapacity 2
  for name in programs do
    images := images.push (← IO.FS.readBinFile s!"tests/programs/{name}.so")
  -- what each tag's transactions come to, by the interpreter alone
  let tags := #["one", "two", "three"]
  let mut expected : Array String := Array.emptyWithCapacity 6
  for i in [0:images.size] do
    for tag in tags do
      expected := expected.push (interpreted images[i]! (key programs[i]!) 7 tag)
  -- 1. six processes at once
  let mut pids : Array UInt64 := Array.emptyWithCapacity 6
  for c in [0:6] do
    let pid ← Sys.fork
    if pid == 0 then
      Sys.dieWithParent
      let mut bad : UInt64 := 0
      for i in [0:images.size] do
        -- (shared, or, if it found the code being made by another for longer than it waits, its own)
        let p := shared images[i]! (key programs[i]!) 7
        if p.native == 0 then
          bad := 2
        -- (each in its own order, so that they translate different parts at the same time)
        for t in [0:tags.size] do
          let k := (t + c) % tags.size
          if translatedRun p (key programs[i]!) (tags[k]!) != expected[i * tags.size + k]! then
            bad := 1
      Sys.exit bad
      return
    pids := pids.push pid
  let mut ends : Array UInt64 := Array.emptyWithCapacity 6
  for pid in pids do
    ends := ends.push (← waitFor pid)
  let mut endText := ""
  for e in ends do
    endText := endText ++ s!" {e}"
  IO.println s!"six processes running both programs at once, each as the interpreter (exit statuses):{endText}"
  -- 2. their code, found here
  for i in [0:images.size] do
    let p := shared images[i]! (key programs[i]!) 7
    let base := p.native - Jit.entryAt.toUInt64
    let found := p.native != 0 && Fast.codeRead (base + Jit.sharedAt.toUInt64) != 0
    let held := if p.native == 0 then 0 else Jit.held base p.count
    let mut same := true
    for t in [0:tags.size] do
      if translatedRun p (key programs[i]!) (tags[t]!) != expected[i * tags.size + t]! then
        same := false
    IO.println s!"{programs[i]!}: found shared here {found}, holding their runs before any ran here {held > 0}, and runs here as the interpreter {same}; given back {Jit.empty base p.count}"
  -- 3. killed while making the code
  let image := images[0]!
  let id := key programs[0]!
  let mut fine := 0
  let mut statuses : Array UInt64 := Array.emptyWithCapacity 20
  for r in [0:20] do
    let since : UInt64 := 100 + r.toUInt64
    let want := interpreted image id since "after"
    let pid ← Sys.fork
    if pid == 0 then
      Sys.dieWithParent
      let p := shared image id since
      let mut n : UInt64 := 0
      for t in [0:1000] do
        n := n + (translatedRun p id s!"killed {t}").length.toUInt64
      Sys.exit (if n == 0 then 3 else 4)
      return
    -- (killed 0 to 3.8 ms after it was forked)
    let start ← Sys.nowUs
    while (← Sys.nowUs) - start < 200 * r.toUInt64 do
      pure ()
    Sys.kill pid 9
    statuses := statuses.push ((← waitFor pid) &&& 0x7F)
    if translatedRun (shared image id since) id "after" == want then
      fine := fine + 1
  let mut killed := 0
  for st in statuses do
    if st == 9 then
      killed := killed + 1
  IO.println s!"20 processes killed while making a program's code (by SIGKILL: {killed}); the next ran it as the interpreter: {fine} of 20"
  -- 4. past what new programs may bring (`Jit.sharedMostOf`): set just above what is made so far
  let made := Fast.codeRead dir
  let capSet := Fast.codeSwap (dir + 8) 0 (made + 1) == 0
  -- (in turn: a version met before the bound is reached, whose runs pass it; then one met after; then the first again)
  let mut seen : Array UInt64 := Array.emptyWithCapacity 3
  for step in [0:3] do
    let since : UInt64 := if step == 1 then 401 else 400
    let want := interpreted image id since s!"capped {step}"
    let pid ← Sys.fork
    if pid == 0 then
      Sys.dieWithParent
      let p := shared image id since
      let isShared := p.native != 0 && Fast.codeRead (p.native - Jit.entryAt.toUInt64 + Jit.sharedAt.toUInt64) != 0
      let same := translatedRun p id s!"capped {step}" == want
      Sys.exit ((if same then 0 else 1) + (if isShared then 2 else 0) + (if p.native != 0 then 4 else 0))
      return
    seen := seen.push ((← waitFor pid) >>> 8)
  -- (6: as the interpreter, shared, with machine code; 4: as the interpreter, its own machine code)
  IO.println s!"past the bound ({capSet}): met before it, shared and as the interpreter {seen[0]! == 6}; met after it, code of its own and as the interpreter {seen[1]! == 4}; the first again, still shared and as the interpreter {seen[2]! == 6}"
