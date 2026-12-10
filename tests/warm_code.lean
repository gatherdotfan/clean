import Solana.Bank
import Solana.WarmCode
import Sys

/-! Machine code translated before the first block (`replay --warm-code`: `WarmCode`).

1. Each of two token programs runs transactions with its code shared and translated as it runs; the runs made
   are written down (`WarmCode.entryOf`), through the file (`encode`, `decode`), and translated ahead into the
   same program registered at a second address (`WarmCode.ahead`), whose stretch is new. The two stretches must
   then be the same, byte for byte: the table (where each run is), how far each part is filled, the runs, and
   their rarely run code; and the transactions must run on the second as the interpreter runs them, with
   nothing more translated as they run. The same again a step at a time, as a worker does it (`WarmCode.stepAhead`,
   each program checked and given its stretch, then its runs four at a time): each stretch the same.
2. The file is only a hint: a file that does not read as one (a byte changed, other rules, another magic, cut
   short), a version that is not the one written down (upgraded since, another program's file at that
   address), a run said to begin where none can (inside a two-word instruction, past the end, at an instruction
   the machine code does not carry out), a program not registered, and a deadline already passed each mean
   nothing is translated ahead for it, and its transactions run as the interpreter runs them.
3. Twenty times, a process translating a program's runs ahead (`WarmCode.translate`) is killed with SIGKILL at a different moment, as one still at work at the deadline is: the stretch must
   be left whole (each run its table names where runs are, within what is filled), and the program's transactions
   must then run as the interpreter runs them, what is missing translated as they run.
4. Ten times, a process checking its share (`WarmCode.prepareSome`, as each worker's `stepAhead` does) of twenty
   versions, half of them written down wrong (a run said to begin past the end, the last thing checked), is
   killed at a different moment: none of those written down wrong may have a stretch in the directory (a stretch
   is made only once its version is checked), and each version must then run as the interpreter runs it, its
   code found shared or made as it runs.

Native only: under the official toolchain there is no machine code. -/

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

/-- The program in `image` as registered from slot `since`. -/
def program (image : ByteArray) (since : UInt64) : Sbpf.Program := { (Sbpf.parse image).verified with since := since }

def machineWith (id : ByteArray) (p : Sbpf.Program) : Sbpf.Machine := (Sbpf.Machine.create ⟨1000, 0, 0, 0, 0⟩ 200000).add id p

/-- What the interpreter alone makes of `tag`'s transactions. -/
def interpreted (image : ByteArray) (id : ByteArray) (since : UInt64) (tag : String) : String :=
  tokenRun (machineWith id { program image since with uses := Sbpf.settled }) id tag

def tags : Array String := #["one", "two"]

/-- Whether every tag's transactions run on `p` (registered at `id`) as the interpreter runs them. -/
def asInterpreted (image : ByteArray) (p : Sbpf.Program) (id : ByteArray) (since : UInt64) : Bool := Id.run do
  let mut same := true
  for tag in tags do
    if tokenRun (machineWith id p) id tag != interpreted image id since tag then
      same := false
  return same

/-- Whether the stretches at `a` and `b` (of a program of `count` instructions) are the same, byte for byte: how
far each part is filled, the table, the runs and their rarely run code. -/
def sameStretch (a b : UInt64) (count : Nat) : Bool := Id.run do
  let fill := Fast.codeRead a
  let coldFill := Fast.codeRead (a + 8)
  if fill != Fast.codeRead b || coldFill != Fast.codeRead (b + 8) then
    return false
  let mut same := true
  -- (the table, to the end of the instructions' places)
  for k in [0:(count + 1) / 2] do
    let o := (Jit.tableAt + 8 * k).toUInt64
    if Fast.codeRead (a + o) != Fast.codeRead (b + o) then
      same := false
  let mut o := (Jit.startOf count).toUInt64
  while o < fill do
    if Fast.codeRead (a + o) != Fast.codeRead (b + o) then
      same := false
    o := o + 8
  o := (Jit.coldOf count).toUInt64
  while o < coldFill do
    if Fast.codeRead (a + o) != Fast.codeRead (b + o) then
      same := false
    o := o + 8
  return same

/-- `file` with the eight bytes at `at_` replaced by `v`, and its check made again. -/
def rewritten (file : ByteArray) (at_ : Nat) (v : UInt64) : ByteArray :=
  let body := file.extract 0 (file.size - 8)
  let edited := Wire.putU64 (body.extract 0 at_) v ++ body.extract (at_ + 8) body.size
  Wire.putU64 edited (XXHash.hash64 edited)

/-- `ahead` on the program in `image` registered at `id` from `since` (or `other`'s, if not empty), with `file`:
what was done, and whether its transactions then run as the interpreter runs them. -/
def tryFile (image other : ByteArray) (id : ByteArray) (since : UInt64) (file : ByteArray) (deadline : UInt64)
    : IO String := do
  let used := if other.size != 0 then other else image
  let m := machineWith id (program used since)
  let (m2, done) ← WarmCode.ahead m (WarmCode.decode file) deadline
  let i := m2.find id
  let p := m2.programs[i]!
  let runs := if p.native == 0 then 0 else Jit.held (p.native - Jit.entryAt.toUInt64) p.count
  return s!"taken {done.programs}, refused {done.refused}, late {done.late}, code made ahead {runs != 0}, runs as the interpreter {asInterpreted used p id since}"

/-- Whether `a` and `b` hold the same numbers in the same order. -/
def sameNats (a b : Array Nat) : Bool := Id.run do
  if a.size != b.size then
    return false
  for i in [0:a.size] do
    if a[i]! != b[i]! then
      return false
  return true

/-- The file of `e` with one more run, said to begin at `pc`. -/
def withPc (e : WarmCode.Entry) (pc : Nat) : ByteArray := WarmCode.encode #[{ e with pcs := e.pcs.push pc }]

/-- Whether the stretch at `base` (of a program of `count` instructions) is whole: each part filled within its
bounds, and each run its table names at a run's place within what is filled. -/
def whole (base : UInt64) (count : Nat) : Bool := Id.run do
  let start := (Jit.startOf count).toUInt64
  let cold := (Jit.coldOf count).toUInt64
  let fill := Fast.codeRead base
  let coldFill := Fast.codeRead (base + 8)
  if fill < start || fill > cold || coldFill < cold || coldFill > (Jit.sizeOf count).toUInt64 then
    return false
  for pc in [0:count] do
    let slot := base + (Jit.tableAt + 4 * pc).toUInt64
    let word := Fast.codeRead (slot &&& 0xFFFFFFFFFFFFFFF8)
    let v := (word >>> ((slot &&& 4) * 8)) &&& 0xFFFFFFFF
    if v != 0 then
      let place := v + Jit.tableAt.toUInt64
      if place < start || place >= fill || (place - start) % 16 != 0 then
        return false
  return true

/-- Sleeps `us` microseconds. -/
def sleepUs (us : UInt64) : IO Unit := do
  let ts := Sys.scratch 16
  let tp := Unsafe.addr ts
  Mem.store64 (tp + 24) (us / 1000000)
  Mem.store64 (tp + 32) ((us % 1000000) * 1000)
  let _ ← Sys.syscall 35 (tp + 24) 0 0 0 0 0
  pure ()

/-- Waits for child `pid`. -/
def waitFor (pid : UInt64) : IO Unit := do
  let _ ← Sys.syscall 61 pid 0 0 0 0 0
  pure ()

def programs : Array String := #["spl_token_2022-10.0.0", "pinocchio_token_program"]

def main : IO Unit := do
  let dir := Fast.codeShare Jit.sharedEntries
  IO.println s!"the memory for machine code made to be shared: {dir != 0}"
  let mut images : Array ByteArray := Array.emptyWithCapacity 2
  for name in programs do
    images := images.push (← IO.FS.readBinFile s!"tests/programs/{name}.so")
  let far := (← Sys.monoMs) + 600000
  -- 1. translated as it runs, then ahead
  let mut files : Array ByteArray := Array.emptyWithCapacity 2
  let mut lazies : Array Sbpf.Program := Array.emptyWithCapacity 2
  let mut lazyEntries : Array WarmCode.Entry := Array.emptyWithCapacity 2
  for i in [0:images.size] do
    let image := images[i]!
    let name := programs[i]!
    let lazyId := key s!"{name} as it runs"
    let lazyP := (program image 7).translatedAs lazyId
    let lazySame := asInterpreted image lazyP lazyId 7
    let e := WarmCode.entryOf lazyP lazyId
    lazies := lazies.push lazyP
    lazyEntries := lazyEntries.push e
    -- (the same version registered at a second address: the entry written down for it)
    let aheadId := key s!"{name} ahead"
    let keys := (program image 7).shareKeys aheadId
    let file := WarmCode.encode #[{ e with id := aheadId, h1 := keys.1, h2 := keys.2 }]
    files := files.push file
    let decoded := WarmCode.decode file
    let (m2, done) ← WarmCode.ahead (machineWith aheadId (program image 7)) decoded far
    let p := m2.programs[m2.find aheadId]!
    let lazyBase := lazyP.native - Jit.entryAt.toUInt64
    let aheadBase := p.native - Jit.entryAt.toUInt64
    let shared := p.native != 0 && Fast.codeRead (aheadBase + Jit.sharedAt.toUInt64) != 0
    let same := p.native != 0 && sameStretch lazyBase aheadBase p.count
    let fill := Fast.codeRead aheadBase
    let coldFill := Fast.codeRead (aheadBase + 8)
    let aheadSame := asInterpreted image p aheadId 7
    let grew := Fast.codeRead aheadBase != fill || Fast.codeRead (aheadBase + 8) != coldFill
    IO.println s!"{name}: as it runs, as the interpreter {lazySame}, {e.pcs.size} runs written down ({decoded.size} entry read back, of {(decoded[0]!).pcs.size} runs, the same {sameNats (decoded[0]!).pcs e.pcs}); ahead: {done.programs} program, {done.runs} runs, refused {done.refused}, late {done.late}, shared {shared}"
    IO.println s!"{name}: the stretch made ahead the same as the one made as it ran, byte for byte: {same}; runs as the interpreter {aheadSame}; translated more as it ran {grew}"
  -- (both, a step at a time, as a worker does)
  let mut both : Sbpf.Machine := Sbpf.Machine.create ⟨1000, 0, 0, 0, 0⟩ 200000
  let mut bothEntries : Array WarmCode.Entry := Array.emptyWithCapacity 2
  for i in [0:images.size] do
    let stepId := key s!"{programs[i]!} a step at a time"
    let keys := (program images[i]! 7).shareKeys stepId
    both := both.add stepId (program images[i]! 7)
    bothEntries := bothEntries.push { lazyEntries[i]! with id := stepId, h1 := keys.1, h2 := keys.2 }
  let mut stepAt := 0
  let mut runAt := 0
  let mut ready := 0
  let mut steps := 0
  while stepAt < 2 && steps < 100000 do
    let (m3, k2, j2, r2) ← WarmCode.stepAhead both bothEntries #[0, 1] stepAt runAt ready 4
    both := m3
    stepAt := k2
    runAt := j2
    ready := r2
    steps := steps + 1
  for i in [0:images.size] do
    let stepId := key s!"{programs[i]!} a step at a time"
    let p := both.programs[both.find stepId]!
    let same := p.native != 0 && sameStretch (lazies[i]!.native - Jit.entryAt.toUInt64) (p.native - Jit.entryAt.toUInt64) p.count
    IO.println s!"{programs[i]!}: ahead a step at a time ({steps} steps in all): the same as made as it ran, byte for byte: {same}; runs as the interpreter {asInterpreted images[i]! p stepId 7}"
  -- 2. a hint, never more
  let image := images[0]!
  let name := programs[0]!
  let id := key s!"{name} ahead"
  let file := files[0]!
  let e := (WarmCode.decode file)[0]!
  let p := program image 7
  -- (as written, at an address of its own, so that its stretch is new: taken)
  let fresh := key s!"{name} as written"
  let freshKeys := p.shareKeys fresh
  let freshFile := WarmCode.encode #[{ e with id := fresh, h1 := freshKeys.1, h2 := freshKeys.2 }]
  IO.println s!"as written: {← tryFile image ByteArray.empty fresh 7 freshFile far}"
  -- (the others at the address whose stretch part 1 filled: one taken would show as code made ahead)
  let flipped := (file.extract 0 40).push ((Wire.u8 file 40).toUInt8 ^^^ 1) ++ file.extract 41 file.size
  IO.println s!"a byte changed: {(WarmCode.decode flipped).size} entries read; {← tryFile image ByteArray.empty id 7 flipped far}"
  let otherRules := rewritten file 8 (WarmCode.rules + 1)
  IO.println s!"other rules: {(WarmCode.decode otherRules).size} entries read; {← tryFile image ByteArray.empty id 7 otherRules far}"
  let otherMagic := rewritten file 0 (Wire.u64 "warmcod0".toUTF8 0)
  IO.println s!"another magic: {(WarmCode.decode otherMagic).size} entries read; {← tryFile image ByteArray.empty id 7 otherMagic far}"
  let cut := file.extract 0 (file.size - 1)
  IO.println s!"cut short: {(WarmCode.decode cut).size} entries read; {← tryFile image ByteArray.empty id 7 cut far}"
  IO.println s!"empty: {(WarmCode.decode ByteArray.empty).size} entries read; {← tryFile image ByteArray.empty id 7 ByteArray.empty far}"
  -- (the version: upgraded since, so registered from a later slot; another program's file at the address)
  IO.println s!"upgraded since: {← tryFile image ByteArray.empty id 8 file far}"
  IO.println s!"another program's file: {← tryFile image images[1]! id 7 file far}"
  -- (runs said to begin where none can)
  let mut inside := 0
  let mut never := 0
  let mut pc := 0
  while pc < p.count do
    let word := p.code[pc]!
    if word &&& 0xFF == 0x18 && inside == 0 then
      inside := pc + 1
    if never == 0 && Jit.classOf word pc p.count p.syscalls[pc]! p.calls[pc]! p.version.toUInt64 >= 2 then
      never := pc
    pc := pc + (if word &&& 0xFF == 0x18 then 2 else 1)
  IO.println s!"inside a two-word instruction ({inside != 0}): {← tryFile image ByteArray.empty id 7 (withPc e inside) far}"
  IO.println s!"past the end: {← tryFile image ByteArray.empty id 7 (withPc e p.count) far}"
  IO.println s!"at an instruction the machine code does not carry out ({never != 0}): {← tryFile image ByteArray.empty id 7 (withPc e never) far}"
  IO.println s!"not registered: {← tryFile image ByteArray.empty (key "nobody") 7 file far}"
  -- (registered only as its version, as `replay --main-program-stubs` leaves this process's programs: registered
  -- again at the end of a run, with its code, before its entry is written down)
  let stubbed := (machineWith (key "real") (program image 7)).add (key "stub") (Sbpf.Program.deferred 7 image.size false)
  let again := WarmCode.toRegister stubbed #[key "real", key "stub", key "nobody"]
  let order := if h : 1 < again.size then again[0] == key "stub" && again[1] == key "nobody" else false
  IO.println s!"registered again at the end: {again.size} of 3 (the version only, then the one not registered: {order})"
  IO.println s!"past the deadline: {← tryFile image ByteArray.empty id 7 file 0}"
  -- 3. killed while translating ahead
  let lazyE := lazyEntries[0]!
  let mut wholeCount := 0
  let mut sameCount := 0
  let mut wholeAfter := 0
  for r in [0:20] do
    let since : UInt64 := 100 + r.toUInt64
    let at_ := key s!"{name} killed {r}"
    let keys := (program image since).shareKeys at_
    let entries := #[{ lazyE with id := at_, h1 := keys.1, h2 := keys.2 }]
    let (m2, taken, _) := WarmCode.prepare (machineWith at_ (program image since)) entries
    let pid ← Sys.fork
    if pid == 0 then
      Sys.dieWithParent
      let _ ← WarmCode.translate m2 entries taken far
      Sys.exit 0
      return
    sleepUs (r.toUInt64 * 100)
    Sys.kill pid 9
    waitFor pid
    let q := m2.programs[m2.find at_]!
    let base := q.native - Jit.entryAt.toUInt64
    if q.native != 0 && whole base q.count then
      wholeCount := wholeCount + 1
    if asInterpreted image q at_ since then
      sameCount := sameCount + 1
    if q.native != 0 && whole base q.count then
      wholeAfter := wholeAfter + 1
  IO.println s!"killed while translating ahead, 20 times: the stretch whole {wholeCount}, runs as the interpreter {sameCount}, whole after {wholeAfter}"
  -- 4. killed while checking its share
  let mut published := 0
  let mut sameChecked := 0
  for r in [0:10] do
    let mut m4 : Sbpf.Machine := Sbpf.Machine.create ⟨1000, 0, 0, 0, 0⟩ 200000
    let mut entries4 : Array WarmCode.Entry := Array.emptyWithCapacity 20
    let mut which : Array Nat := Array.emptyWithCapacity 20
    for k in [0:20] do
      let since : UInt64 := 200 + (20 * r + k).toUInt64
      let at_ := key s!"{name} checked {r} {k}"
      let keys := (program image since).shareKeys at_
      m4 := m4.add at_ (program image since)
      let pcs := if k % 2 == 1 then lazyE.pcs.push p.count else lazyE.pcs
      entries4 := entries4.push { lazyE with id := at_, h1 := keys.1, h2 := keys.2, pcs := pcs }
      which := which.push k
    let pid ← Sys.fork
    if pid == 0 then
      Sys.dieWithParent
      let (m5, taken, _) := WarmCode.prepareSome m4 entries4 which
      let _ ← WarmCode.translate m5 entries4 taken far
      Sys.exit 0
      return
    sleepUs (r.toUInt64 * 300)
    Sys.kill pid 9
    waitFor pid
    for k in [0:20] do
      let since : UInt64 := 200 + (20 * r + k).toUInt64
      let at_ := key s!"{name} checked {r} {k}"
      if k % 2 == 1 && WarmCode.sharedBase (program image since) at_ != 0 then
        published := published + 1
      if asInterpreted image ((program image since).translatedAs at_) at_ since then
        sameChecked := sameChecked + 1
  IO.println s!"killed while checking its share, 10 times: versions written down wrong given a stretch {published}, versions running as the interpreter {sameChecked} of 200"
