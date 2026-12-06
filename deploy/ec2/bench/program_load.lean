import Solana.Bank
import Sys

/-! Where the time of loading a program goes, the first time it runs and after (finding E24 of mainnet run 4:
blocks whose "accounts read" took 300-800 ms with the disk idle).

    build/leanc -I rt -I lib -I client -o build/bench-program-load deploy/ec2/bench/program_load.lean
    taskset -c 4 build/bench-program-load [rounds]

A program a transaction calls is registered where the transaction runs before it runs: by the executor
(`RunReplay.step`: `Bank.withPrograms`, for its version) and by every worker it goes to (`Parallel.worker`:
`withPrograms` of the code it was sent). Registering is reading the ELF (`Sbpf.parse`) and checking every
instruction (`Program.verified`). The first time it runs, it gets its stretch of machine code
(`Program.translated`), and each run of its instructions is translated as it first runs (`Program.extend`).

For real programs of tests/programs, each `rounds` times from a fresh copy of the file, the median ms of:
- `parse`, `verify`, `stretch` (`translated`): what registering costs, on the executor and on each worker;
- `cold`: a token program's transactions the first time they run on a fresh registration (InitializeMint2,
  two InitializeAccount3, MintTo, Transfer), every run translated as it first runs;
- `warm`: the same transactions again, on other accounts, with that machine code there.

Then the memory one registration of each program holds (RssAnon, the process's own memory, as the run's
`procs.log` counts a worker's): 16 registrations each, under addresses of their own, as a worker that has
run 16 programs of that size holds them. What the transactions left must be the same cold and warm, and
on the same accounts (a second cold run of them, after), or the bench says so. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

def le64 (v : UInt64) : ByteArray := Wire.putU64 (ByteArray.emptyWithCapacity 8) v

def zeroBytes (n : Nat) : ByteArray := Sbpf.zeros ByteArray.empty n

/-- A number field of /proc/self/status, in kB (`field` such as "RssAnon:"). -/
def statusKb (field : String) : IO Nat := do
  let text ← Sys.readFile "/proc/self/status" 65536
  let f := field.toUTF8
  for hi : i in [0:text.size] do
    let mut hit := i + f.size <= text.size
    for hj : j in [0:f.size] do
      if hit && text.get! (i + j) != f.get! j then
        hit := false
    if hit then
      let mut n := 0
      let mut k := i + f.size
      while k < text.size && text.get! k != 10 do
        let c := text.get! k
        if c >= 48 && c <= 57 then
          n := 10 * n + (c - 48).toNat
        k := k + 1
      return n
  return 0

/-- Makes the work that gave `n` be done before what follows (a pure result is otherwise worked out where it
is first needed). -/
def force (n : Nat) : IO Unit := do
  if n == 0xFFFFFFFFFFFF then
    IO.println "(never)"

def sorted (xs : Array UInt64) : Array UInt64 := Id.run do
  let mut out : Array UInt64 := Array.emptyWithCapacity xs.size
  for x in xs do
    let mut next : Array UInt64 := Array.emptyWithCapacity (out.size + 1)
    let mut put := false
    for y in out do
      if !put && x < y then
        next := next.push x
        put := true
      next := next.push y
    out := if put then next else next.push x
  return out

def median (xs : Array UInt64) : UInt64 :=
  let s := sorted xs
  if h : s.size / 2 < s.size then s[s.size / 2] else 0

/-- µs as ms with one decimal. -/
def ms (us : UInt64) : String := s!"{us / 1000}.{(us % 1000) / 100}"

def argNat (i : Nat) (default : Nat) : IO Nat := do
  if (← Sys.argc) <= i then
    return default
  let mut n := 0
  for c in (← Sys.arg i).toUTF8 do
    if c >= 48 && c <= 57 then
      n := 10 * n + (c - 48).toNat
  return if n == 0 then default else n

/-- A token program's transactions (SPL Token's instruction set, which both token programs here have) on
accounts of their own (`tag`): a mint, two token accounts, tokens minted to the first and sent to the
second. The accounts as they left them, and the units, as one string. -/
def tokenRun (m : Sbpf.Machine) (id : ByteArray) (tag : String) : String := Id.run do
  let owner := key s!"{tag} owner"
  let mut accounts : Array Sbpf.Account := #[
    ⟨key s!"{tag} mint", id, 10000000, zeroBytes 82, false⟩,      -- 0
    ⟨key s!"{tag} a", id, 10000000, zeroBytes 165, false⟩,        -- 1
    ⟨key s!"{tag} b", id, 10000000, zeroBytes 165, false⟩,        -- 2
    ⟨owner, Sbpf.systemProgram, 5000000000, ByteArray.empty, false⟩, -- 3
    Sbpf.programAccount id]                                        -- 4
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

def main : IO Unit := do
  let rounds ← argNat 1 7
  let programs := #["spl_token_2022-10.0.0", "anchor_vault", "spl_associated_token_account-1.1.1", "pinocchio_token_program",
    "sysvar_probe"]
  let mut sink := 0
  IO.println "program: file bytes, instructions; parse, verify, stretch ms (median); token transactions cold, warm ms"
  for name in programs do
    let path := s!"tests/programs/{name}.so"
    let mut tp : Array UInt64 := Array.emptyWithCapacity rounds
    let mut tv : Array UInt64 := Array.emptyWithCapacity rounds
    let mut ts : Array UInt64 := Array.emptyWithCapacity rounds
    let mut tc : Array UInt64 := Array.emptyWithCapacity rounds
    let mut tw : Array UInt64 := Array.emptyWithCapacity rounds
    let mut count := 0
    let mut size := 0
    let mut same := true
    for r in [0:rounds] do
      -- (a fresh copy of the file each round: nothing is worked out once for all of them)
      let image ← IO.FS.readBinFile path
      size := image.size
      let t0 ← Sys.nowUs
      let parsed := Sbpf.parse image
      force parsed.count
      let t1 ← Sys.nowUs
      let verified := parsed.verified
      force verified.error.length
      let t2 ← Sys.nowUs
      let p := verified.translated
      force p.native.toNat
      let t3 ← Sys.nowUs
      count := p.count
      tp := tp.push (t1 - t0)
      tv := tv.push (t2 - t1)
      ts := ts.push (t3 - t2)
      if name == "spl_token_2022-10.0.0" || name == "pinocchio_token_program" then
        let id := key s!"{name} {r}"
        let m := (Sbpf.Machine.create ⟨1, 0, 0, 0, 0⟩ 200000).add id p
        let t4 ← Sys.nowUs
        let cold := tokenRun m id s!"cold {r}"
        force cold.length
        let t5 ← Sys.nowUs
        let warm := tokenRun m id s!"warm {r}"
        force warm.length
        let t6 ← Sys.nowUs
        tc := tc.push (t5 - t4)
        tw := tw.push (t6 - t5)
        -- (the same transactions on the same accounts give the same outcome cold or warm: compared by what
        -- they leave, the accounts' own addresses aside)
        let again := tokenRun m id s!"cold {r}"
        if again != cold then
          same := false
      sink := sink + count
    let runs := if tc.size == 0 then "" else s!"; transactions cold {ms (median tc)}, warm {ms (median tw)}{if same then "" else " (OUTCOMES DIFFER)"}"
    IO.println s!"{name}: {size} bytes, {count} instructions; parse {ms (median tp)}, verify {ms (median tv)}, stretch {ms (median ts)}{runs}"
  -- the memory a registration holds
  IO.println "memory held per registration (RssAnon, 16 registrations each):"
  -- (every machine kept to the end: what one gives back is not counted as another's)
  let mut kept : Array Sbpf.Machine := Array.emptyWithCapacity programs.size
  for name in programs do
    let before ← statusKb "RssAnon:"
    let mut m := Sbpf.Machine.create ⟨1, 0, 0, 0, 0⟩ 200000
    let mut size := 0
    for r in [0:16] do
      let image ← IO.FS.readBinFile s!"tests/programs/{name}.so"
      size := image.size
      m := m.add (key s!"{name} held {r}") (Sbpf.parse image).verified
      force m.programs.size
    let after ← statusKb "RssAnon:"
    sink := sink + m.programs.size
    kept := kept.push m
    let per := (after - before) * 1024 / 16
    IO.println s!"{name}: {per / 1024} kB each, {per * 10 / (max size 1) / 10}.{per * 10 / (max size 1) % 10} times its file"
  IO.println s!"({sink}, {kept.size})"
