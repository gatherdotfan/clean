import Solana.Features
import Solana.Epoch
import Encoding.Hex

/-! Features Agave knows by more than one key (`Features.renamed`: agave#17332 gave Agave 4.5 new keys for
features Agave 4.4 knows by others), and those this client has no rules for (`Features.later`): a feature
account under a new key counts as the feature on, as under its old one; one of `later` stops the executor. -/

def account (key owner : ByteArray) (lamports : UInt64) (data : ByteArray) : Sbpf.Account := ⟨key, owner, lamports, data, false⟩

def mem (xs : Array Nat) (x : Nat) : Bool := Id.run do
  for y in xs do
    if y == x then return true
  return false

def memStr (xs : Array String) (x : String) : Bool := Id.run do
  for y in xs do
    if y == x then return true
  return false

def showNats (xs : Array Nat) : String := Id.run do
  let mut out := ""
  for x in xs do
    out := out ++ (if out == "" then "" else " ") ++ toString x
  return out

def onAt (slot : UInt64) : ByteArray := Wire.putU64 (ByteArray.empty.push 1) slot
def waiting : ByteArray := (ByteArray.empty.push 0) ++ Sbpf.zeros ByteArray.empty 8

/-- An account for each of `keys`: those at `on` say they were turned on at slot 100, those at `wait` wait,
the others are the system's, with nothing in them. -/
def accountsWith (keys : Array ByteArray) (on wait : Array Nat) : Array Sbpf.Account := Id.run do
  let mut out : Array Sbpf.Account := Array.emptyWithCapacity keys.size
  for hi : i in [0:keys.size] do
    let key := keys[i]'hi.upper
    out := out.push (
      if mem on i then account key Features.program 953520 (onAt 100)
      else if mem wait i then account key Features.program 953520 waiting
      else account key Sbpf.systemProgram 0 ByteArray.empty)
  return out

def main : IO Unit := do
  let keys := Features.keys
  -- the lists: no key twice, none in both, and every feature's bit in the word
  let mut twice := 0
  for hi : i in [0:Features.ids.size] do
    for hj : j in [0:Features.ids.size] do
      if i < j && Features.ids[i]'hi.upper == Features.ids[j]'hj.upper then twice := twice + 1
    if memStr Features.later (Features.ids[i]'hi.upper) then twice := twice + 1
  for hi : i in [0:Features.later.size] do
    for hj : j in [0:Features.later.size] do
      if i < j && Features.later[i]'hi.upper == Features.later[j]'hj.upper then twice := twice + 1
  IO.println s!"{Features.ids.size} keys of features followed (at most 64), {Features.renamed.size} of them another's, {Features.later.size} of features without rules; keys listed twice: {twice}"
  -- each other key alone, on since slot 100: the feature is on, as by its own key, and is named by the key it is on by
  for r in Features.renamed do
    let set := Features.setOf (Features.slots (accountsWith keys #[r.1] #[]) 1000)
    let own := if h : r.2 < Features.ids.size then Features.ids[r.2] else "?"
    IO.println s!"  {Features.names set}: {own} on: {Features.has set r.2}; slot {Features.slotOf (Features.slots (accountsWith keys #[r.1] #[]) 1000) r.2}"
  -- the rules that ask: system calls, the CPI depth, the fee payer, by the new keys (and big_mod_exp by its release candidate's)
  let newKeys := Features.setOf (Features.slots (accountsWith keys #[36, 40, 41, 46, 51] #[]) 1000)
  IO.println s!"by the new keys: blake3 offered: {Features.offered newKeys Sbpf.sysBlake3}; big_mod_exp offered: {Features.offered newKeys Sbpf.sysBigModExp}; remaining units offered: {Features.offered newKeys Sbpf.sysRemaining}; the CPI depth: {Features.has newKeys Features.cpiNesting8}; the fee payer relaxed: {Features.has newKeys Features.relaxFeePayer}; sha512 offered: {Features.offered newKeys Sbpf.sysSha512}"
  -- both keys on is the feature on once; neither is not on
  let both := Features.setOf (Features.slots (accountsWith keys #[1, 36] #[]) 1000)
  let old := Features.setOf (Features.slots (accountsWith keys #[1] #[]) 1000)
  IO.println s!"blake3 by both keys: {Features.names both}; as by the old alone: {both &&& Features.bit 1 == old}; by none: {Features.setOf (Features.slots (accountsWith keys #[] #[]) 1000)}"
  -- the first block of an epoch: block revenue sharing (missing), waiting under its new key, is turned on there,
  -- its account rewritten, and stops the executor; rent back to 6,960 by its new key too; rent down to 1,322 by
  -- its new key changes rent and goes on
  for wait in #[#[49], #[50], #[47], #[25, 49], #[2, 37]] do
    let accounts := accountsWith keys #[] wait
    let before := Features.slots accounts 432000
    let (after, writes) := Features.activate before accounts 432000
    let newly := Features.setOf after &&& ~~~(Features.setOf before)
    let mut rewrites := ""
    for a in writes do
      rewrites := rewrites ++ s!" {Base58.encode a.key}={Hex.encode a.data}"
    IO.println s!"waiting {showNats wait}: turned on {Features.names newly}; rewrites{rewrites}; stops: {newly &&& Features.missing != 0} ({Features.names (newly &&& Features.missing)}); rent {Features.perByte newly} a byte; the zk token program: {Features.has newly Features.zkToken}"
  -- inflation, the disinflation doubled in epoch 1102 by the new key, as by the old
  let mainnet := Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 ByteArray.empty
    0x3FB47AE147AE147B) 0x3F8EB851EB851EB8) 0x3FC3333333333333) 0) 0
  let year := Epoch.years SlotTime.mainnet 64368000 (1102 * 432000)
  for at_ in #[Features.doubleDisinflation, 52] do
    let mut s := Array.replicate Features.ids.size Features.off
    s := if h : at_ < s.size then s.set at_ 476064000 h else s
    IO.println s!"inflation, doubled by ids[{at_}]: {Hex.encode (Features.inflation mainnet s year)}"
  -- the features without rules: waiting, at the first block of an epoch, or on at the start; not the Feature
  -- program's, or with nothing in it, neither
  let lk := Features.laterKeys
  let secp := 8
  let cases : Array (String × Array Sbpf.Account) := #[
    ("none", accountsWith lk #[] #[]),
    ("secp256r1 waiting", accountsWith lk #[] #[secp]),
    ("secp256r1 on", accountsWith lk #[secp] #[]),
    ("its release candidate's key on, p-ATA waiting", accountsWith lk #[secp + 1] #[20]),
    ("secp256r1's key only funded", (accountsWith lk #[] #[]).set! secp (account (lk[secp]!) Sbpf.systemProgram 1000000 waiting)),
    ("secp256r1's account emptied", (accountsWith lk #[] #[]).set! secp (account (lk[secp]!) Features.program 0 (onAt 100)))]
  for c in cases do
    IO.println s!"{c.1}: stops at an epoch's first block: [{Features.laterOn c.2 true}]; at the start: [{Features.laterOn c.2 false}]"
