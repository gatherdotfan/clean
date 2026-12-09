import Solana.Sbpf

/-! The token program's commonest instructions run as Lean (`Solana.TokenNative`, `--token-native`)
against the same instructions run as sBPF, on the build mainnet runs at the Token program's address
(tests/programs/p_token_mainnet.so, p-token).

Thousands of instructions are made up here: every instruction the native path covers, with every branch
it knows (delegates, wrapped SOL, closing authorities, amounts of zero, accounts to spare that send the
program's entrypoint down its general path, at every point its fast-path checks can stop), and also with
what makes them fail (too few tokens, frozen accounts, wrong owners, missing signatures, a multisig, an
account named twice, addresses that agree in their first byte). Each runs three ways: as sBPF; natively
(`tokenNative` 1), which must give exactly what sBPF gives, compute units, logs, return data and accounts
included, or decline and run as sBPF; and both ways (2), which must never find a difference. With `dump` set
it prints each instruction's path and units instead (for working out `Sbpf.tokenUnits`). -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

def le64 (v : UInt64) : ByteArray := Wire.putU64 (ByteArray.emptyWithCapacity 8) v

def tokenId : ByteArray := Sbpf.tokenProgramId

/-- A token account: mint, owner, amount, optional delegate and delegated amount, state, optional native
reserve (wrapped SOL), optional closing authority. -/
def tokenAccount (mint owner : ByteArray) (amount : UInt64) (delegate : ByteArray) (delegated : UInt64) (state : UInt8)
    (reserve : UInt64) (native : Bool) (closer : ByteArray) : ByteArray := Id.run do
  let mut d := Sbpf.zeros ByteArray.empty 165
  d := mint.copySlice 0 d 0 32
  d := owner.copySlice 0 d 32 32
  d := Sbpf.storeAt d 64 8 amount
  if delegate.size == 32 then
    d := d.set! 72 1
    d := delegate.copySlice 0 d 76 32
  d := d.set! 108 state
  if native then
    d := d.set! 109 1
    d := Sbpf.storeAt d 113 8 reserve
  d := Sbpf.storeAt d 121 8 delegated
  if closer.size == 32 then
    d := d.set! 129 1
    d := closer.copySlice 0 d 133 32
  return d

def mintData (authority : ByteArray) (supply : UInt64) (decimals : UInt8) : ByteArray := Id.run do
  let mut d := Sbpf.zeros ByteArray.empty 82
  if authority.size == 32 then
    d := d.set! 0 1
    d := authority.copySlice 0 d 4 32
  d := Sbpf.storeAt d 36 8 supply
  d := d.set! 44 decimals
  d := d.set! 45 1
  return d

def account (k owner : ByteArray) (lamports : UInt64) (data : ByteArray) : Sbpf.Account := ⟨k, owner, lamports, data, false⟩

/-- A key whose first byte is that of `like`, and the rest another's. -/
def sameFirst (like : ByteArray) (name : String) : ByteArray := (key name).set! 0 (like.get! 0)

/-- One instruction to try. -/
structure Case where
  label : String
  accounts : Array Sbpf.Account
  metas : Array Sbpf.Meta
  data : ByteArray
  /-- run with the rent sysvar's older form (3,480 lamports a byte, threshold 2.0: the same minimum) -/
  oldRent : Bool

def rentOf (len : Nat) : UInt64 := (128 + len).toUInt64 * 6960

/-- Accounts to append, with the data sizes the entrypoint's checks look at. -/
def spareSizes : Array Nat := #[0, 165, 82, 0, 165, 0, 82, 355, 0, 165, 0, 0, 165, 82]

/-- `c` with `extra` more accounts after its own (each new, writable or not), and `shape` choosing their sizes. -/
def withSpare (c : Case) (extra shape : Nat) : Case := Id.run do
  let mut accounts := c.accounts
  let mut metas := c.metas
  for i in [0:extra] do
    let size := spareSizes[(i + shape) % spareSizes.size]!
    accounts := accounts.push (account (key s!"spare {i} {shape}") Sbpf.systemProgram 1000000 (Sbpf.zeros ByteArray.empty size))
    metas := metas.push ⟨accounts.size - 1, false, i % 2 == 0⟩
  return { c with accounts := accounts, metas := metas, label := s!"{c.label} +{extra}/{shape}" }

def system : ByteArray := Sbpf.systemProgram

/-- Transfers and TransferChecked: `delegateKind` 0 none, 1 delegate set and the owner signs, 2 the delegate
signs; `left` what the delegate keeps; native: wrapped SOL; `fault` makes it fail in one of several ways. -/
def transfer (checked : Bool) (delegateKind : Nat) (amount left : UInt64) (native : Bool) (fault : Nat) : Case := Id.run do
  let mint := if native then Sbpf.nativeMintId else key "mint"
  let alice := key "alice"
  let del := if fault == 7 then sameFirst alice "delegate" else key "delegate"
  let delegate := if delegateKind == 0 then ByteArray.empty else del
  let srcState : UInt8 := if fault == 1 then 2 else 1
  let have_ : UInt64 := if fault == 2 then amount - 1 else amount + 1000
  let reserve := rentOf 165
  let srcLamports := if native then have_ + reserve else 2039280
  let dstMint := if fault == 3 then key "other mint" else mint
  let src := account (key "src") (if fault == 4 then system else tokenId) srcLamports
    (tokenAccount mint alice have_ delegate (if delegateKind == 2 then amount + left else 77) srcState reserve native ByteArray.empty)
  let dst := account (key "dst") tokenId (if native then 5000 + reserve else 2039280)
    (tokenAccount dstMint (key "bob") 5000 ByteArray.empty 0 1 reserve native ByteArray.empty)
  let authKey := if delegateKind == 2 then del else alice
  let authData := if fault == 5 then Sbpf.zeros ByteArray.empty 355 else ByteArray.empty
  let auth := account authKey (if fault == 5 then tokenId else system) 1000000 authData
  let mintAcct := account mint tokenId 1461600 (mintData alice 1000000000 (if fault == 6 then 3 else 6))
  let signs := fault != 8
  let data := if checked then ((ByteArray.empty.push 12) ++ le64 amount).push 6 else (ByteArray.empty.push 3) ++ le64 amount
  if checked then
    return ⟨s!"transferChecked d{delegateKind} a{amount} l{left} n{native} f{fault}", #[src, mintAcct, dst, auth],
      #[⟨0, false, true⟩, ⟨1, false, false⟩, ⟨2, false, fault != 9⟩, ⟨3, signs, false⟩], data, false⟩
  return ⟨s!"transfer d{delegateKind} a{amount} l{left} n{native} f{fault}", #[src, dst, auth],
    #[⟨0, false, true⟩, ⟨1, false, fault != 9⟩, ⟨2, signs, false⟩], data, false⟩

def closeAccount (native closer dstToken : Bool) (fault : Nat) : Case := Id.run do
  let mint := if native then Sbpf.nativeMintId else key "mint"
  let alice := key "alice"
  let closerKey := if closer then key "closer" else ByteArray.empty
  let owner := if fault == 4 then system else if fault == 7 then sameFirst system "owner" else alice
  let src := account (key "src") tokenId 2039280
    (tokenAccount mint owner (if fault == 1 then 5 else if native then 300 else 0) ByteArray.empty 0 (if fault == 2 then 0 else 1)
      (rentOf 165) native closerKey)
  let dst := if dstToken then account (key "dst") tokenId 2039280 (tokenAccount mint alice 1 ByteArray.empty 0 1 0 false ByteArray.empty)
    else account (key "dst") system 1000000 ByteArray.empty
  let auth := account (if closer then key "closer" else alice) system 1000000 (if fault == 5 then Sbpf.zeros ByteArray.empty 355 else ByteArray.empty)
  return ⟨s!"closeAccount n{native} c{closer} t{dstToken} f{fault}", #[src, dst, auth],
    #[⟨0, false, fault != 9⟩, ⟨1, false, true⟩, ⟨2, fault != 8, false⟩], ByteArray.empty.push 9, false⟩

def syncNative (oldRent : Bool) (fault : Nat) : Case :=
  let reserve := rentOf 165
  let a := account (key "wsol") (if fault == 4 then system else tokenId) (if fault == 1 then reserve - 1 else reserve + 123456)
    (tokenAccount Sbpf.nativeMintId (key "alice") 0 ByteArray.empty 0 1 reserve (fault != 2) ByteArray.empty)
  ⟨s!"syncNative r{oldRent} f{fault}", #[a], #[⟨0, false, fault != 9⟩], ByteArray.empty.push 17, oldRent⟩

def initAccount3 (oldRent native : Bool) (fault : Nat) : Case :=
  let mint := if native then Sbpf.nativeMintId else if fault == 7 then sameFirst Sbpf.nativeMintId "mint" else key "mint"
  let lamports := if fault == 1 then rentOf 165 - 1 else rentOf 165 + 999
  let a := account (key "new") tokenId lamports
    (if fault == 2 then tokenAccount mint (key "x") 0 ByteArray.empty 0 1 0 false ByteArray.empty else Sbpf.zeros ByteArray.empty 165)
  let mintAcct := account mint (if fault == 4 then system else tokenId) 1461600
    (if native then ByteArray.empty else if fault == 3 then Sbpf.zeros ByteArray.empty 82 else mintData (key "alice") 0 6)
  ⟨s!"initializeAccount3 r{oldRent} n{native} f{fault}", #[a, mintAcct], #[⟨0, false, fault != 9⟩, ⟨1, false, false⟩],
    (ByteArray.empty.push 18) ++ key "owner", oldRent⟩

def getSize (fault : Nat) : Case :=
  let mint := account (key "mint") (if fault == 4 then system else tokenId) 1461600
    (if fault == 3 then Sbpf.zeros ByteArray.empty 82 else mintData (key "alice") 0 6)
  ⟨s!"getAccountDataSize f{fault}", #[mint], #[⟨0, false, false⟩], ByteArray.empty.push 21, false⟩

def immutableOwner (fault : Nat) : Case :=
  let a := account (key "new") tokenId 2039280
    (if fault == 2 then tokenAccount (key "mint") (key "x") 0 ByteArray.empty 0 1 0 false ByteArray.empty else Sbpf.zeros ByteArray.empty 165)
  ⟨s!"initializeImmutableOwner f{fault}", #[a], #[⟨0, false, true⟩], ByteArray.empty.push 22, false⟩

def mintTo (checked : Bool) (amount : UInt64) (fault : Nat) : Case :=
  let alice := key "alice"
  let mint := account (key "mint") tokenId 1461600 (mintData (if fault == 3 then ByteArray.empty else alice) 1000 (if fault == 6 then 2 else 6))
  let dst := account (key "dst") tokenId 2039280
    (tokenAccount (if fault == 7 then key "other" else key "mint") (key "bob") 7 ByteArray.empty 0 (if fault == 1 then 2 else 1) 0 false ByteArray.empty)
  let auth := account alice system 1000000 (if fault == 5 then Sbpf.zeros ByteArray.empty 355 else ByteArray.empty)
  let data := if checked then ((ByteArray.empty.push 14) ++ le64 amount).push 6 else (ByteArray.empty.push 7) ++ le64 amount
  ⟨s!"mintTo c{checked} a{amount} f{fault}", #[mint, dst, auth], #[⟨0, false, fault != 9⟩, ⟨1, false, true⟩, ⟨2, fault != 8, false⟩], data, false⟩

def burn (checked : Bool) (delegateKind : Nat) (amount left : UInt64) (fault : Nat) : Case :=
  let alice := key "alice"
  let del := if fault == 7 then sameFirst alice "delegate" else key "delegate"
  let src := account (key "src") tokenId 2039280
    (tokenAccount (key "mint") (if fault == 4 then system else alice) (if fault == 2 then amount - 1 else amount + 50)
      (if delegateKind == 0 then ByteArray.empty else del) (if delegateKind == 2 then amount + left else 9) (if fault == 1 then 2 else 1) 0 false ByteArray.empty)
  let mint := account (key "mint") tokenId 1461600 (mintData alice 1000000 (if fault == 6 then 2 else 6))
  let auth := account (if delegateKind == 2 then del else alice) system 1000000 ByteArray.empty
  let data := if checked then ((ByteArray.empty.push 15) ++ le64 amount).push 6 else (ByteArray.empty.push 8) ++ le64 amount
  ⟨s!"burn c{checked} d{delegateKind} a{amount} l{left} f{fault}", #[src, mint, auth],
    #[⟨0, false, true⟩, ⟨1, false, fault != 9⟩, ⟨2, fault != 8, false⟩], data, false⟩

/-- Accounts to spare, at most (less one), and the shapes of them tried. -/
def spareMost : Nat := 4
def spareShapes : Array Nat := #[0, 1]

/-- Every case: each made-up instruction, alone and with 1 to 3 accounts to spare in two shapes. -/
def cases : Array Case := Id.run do
  let mut base : Array Case := Array.emptyWithCapacity 512
  let faults := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  for checked in #[false, true] do
    for d in [0:3] do
      for amount in #[0, 5] do
        for left in #[0, 3] do
          for native in #[false, true] do
            for f in faults do
              if (d == 2 || left == 0) && (f == 0 || (amount == 5 && left == 0)) then
                base := base.push (transfer checked d amount.toUInt64 left.toUInt64 native f)
    for d in [0:3] do
      for amount in #[0, 5] do
        for left in #[0, 3] do
          for f in faults do
            if (d == 2 || left == 0) && (f == 0 || (amount == 5 && left == 0)) then
              base := base.push (burn checked d amount.toUInt64 left.toUInt64 f)
    for amount in #[0, 5] do
      for f in faults do
        if f == 0 || amount == 5 then
          base := base.push (mintTo checked amount.toUInt64 f)
  for native in #[false, true] do
    for closer in #[false, true] do
      for dstToken in #[false, true] do
        for f in faults do
          base := base.push (closeAccount native closer dstToken f)
    for oldRent in #[false, true] do
      for f in faults do
        base := base.push (initAccount3 oldRent native f)
  for f in faults do
    for oldRent in #[false, true] do
      base := base.push (syncNative oldRent f)
    base := base.push (getSize f)
    base := base.push (immutableOwner f)
  let mut all : Array Case := Array.emptyWithCapacity 8192
  for c in base do
    all := all.push c
    for extra in [1:spareMost] do
      for shape in spareShapes do
        all := all.push (withSpare c extra shape)
  return all

def same (a b : Sbpf.State) : Bool := Id.run do
  if a.status != b.status || a.r0 != b.r0 || a.units != b.units || a.returnData != b.returnData || a.logs.size != b.logs.size then
    return false
  for i in [0:a.logs.size] do
    if a.logs[i]! != b.logs[i]! then
      return false
  if a.accounts.size != b.accounts.size then
    return false
  for i in [0:a.accounts.size] do
    let x := a.accounts[i]!
    let y := b.accounts[i]!
    if x.key != y.key || x.owner != y.owner || x.lamports != y.lamports || x.data != y.data then
      return false
  return true


def dump : Bool := false

def main : IO Unit := do
  let elf ← IO.FS.readBinFile "tests/programs/p_token_mainnet.so"
  let token := Sbpf.load elf
  IO.println s!"p-token: {elf.size} bytes, {token.count} instructions, handler {token.handler}"
  let m1 := (Sbpf.Machine.create ⟨1, 0, 0, 0, 0⟩ 200000).add tokenId token
  let older := (Wire.putU64 (Wire.putU64 (ByteArray.emptyWithCapacity 17) 3480) 0x4000000000000000).push 50
  let m2 := { m1 with sysvars := { m1.sysvars with rent := older } }
  let mut handled : Array Nat := Array.replicate 256 0
  let mut seen : Array Nat := Array.replicate 256 0
  let mut declined : Array Nat := Array.replicate 16 0
  let mut differ : Nat := 0
  let mut shadowStops : Nat := 0
  let mut succeeded : Nat := 0
  let mut budgets : Nat := 0
  let all := cases
  for c in all do
    let m0 := if c.oldRent then m2 else m1
    let disc := if c.data.size > 0 then (c.data.get! 0).toNat else 0
    let ref := Sbpf.process m0 c.accounts tokenId c.metas c.data
    let plan := Sbpf.tokenPlan m0 c.accounts c.metas c.data tokenId
    if dump then
      IO.println s!"{c.label}\t{Sbpf.hex64 plan.path}\t{plan.declined}\t{ref.status}\t{ref.units}"
    else
      let native := Sbpf.process { m0 with tokenNative := 1 } c.accounts tokenId c.metas c.data
      let both := Sbpf.process { m0 with tokenNative := 2 } c.accounts tokenId c.metas c.data
      seen := seen.set! disc (seen[disc]! + 1)
      if ref.status == 0 then
        succeeded := succeeded + 1
      let how := if h : 0 < native.trace.size then native.trace[0].how else 0
      if how &&& 0xFF == 1 then
        handled := handled.set! disc (handled[disc]! + 1)
      else
        let why := ((how >>> 8) &&& 0xFF).toNat
        declined := declined.set! (min why 15) (declined[min why 15]! + 1)
      if !(same ref native) then
        differ := differ + 1
        IO.println s!"DIFFERENT {c.label}: sBPF {Sbpf.outcome ref} {ref.units} units, native {Sbpf.outcome native} {native.units} units (path {Sbpf.hex64 plan.path})"
      if both.status != ref.status || !(same ref both) then
        shadowStops := shadowStops + 1
        IO.println s!"SHADOW STOPPED {c.label}: {both.detail}"
      -- the budget running out where the instruction would end, or one unit before: the sBPF run decides
      if how &&& 0xFF == 1 then
        for less in #[(0 : UInt64), 1, 2] do
          let tight := { m0 with budget := ref.units - less }
          let a := Sbpf.process tight c.accounts tokenId c.metas c.data
          let b := Sbpf.process { tight with tokenNative := 1 } c.accounts tokenId c.metas c.data
          budgets := budgets + 1
          if !(same a b) then
            differ := differ + 1
            IO.println s!"DIFFERENT {c.label}, budget {ref.units - less}: sBPF {Sbpf.outcome a} {a.units}, native {Sbpf.outcome b} {b.units}"
  if dump then
    return
  IO.println s!"{all.size} instructions, {succeeded} succeed as sBPF"
  for d in [0:256] do
    if seen[d]! > 0 then
      IO.println s!"  instruction {d}: {seen[d]!} tried, {handled[d]!} run natively"
  let mut why := ""
  for i in [0:declined.size] do
    if declined[i]! > 0 then
      why := why ++ s!" {i}:{declined[i]!}"
  IO.println s!"declined, by reason:{why}"
  IO.println s!"the same with the budget at the units the instruction takes, or one or two short: {budgets} runs"
  IO.println s!"natively not as sBPF: {differ}; both ways stopped: {shadowStops}"
