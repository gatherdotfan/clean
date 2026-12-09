import Solana.SbpfBase

/-!
# The token program's commonest instructions, run as Lean (behind `--token-native`)

The address every token transaction names, `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`, has run
p-token (SIMD-0266: the Token program rewritten with Pinocchio) since its migration to the upgradeable
loader. Its code there is fixed: the program has no upgrade authority. This file runs the instructions
mainnet sends it most as Lean code instead of as sBPF, for that one build only, recognized by the
SHA-256 of its file (`pTokenHash`), wherever it is registered.

What a run must give is everything the sBPF run gives: the accounts afterwards, the compute units, the
logs and the return data. The program's own rules are written out below from its source
(solana-program/token `pinocchio/`, p-token v1.0.0, whose program sources are those of the build). Only
runs that succeed are handled: whenever the program would fail, or the runtime would refuse what it did,
or anything is unusual (an account named twice, a multisig, an address that compares in an unusual way),
the native path declines and the program runs as sBPF, as it does without the flag. A successful p-token
run logs nothing.

The compute units are those the sBPF run takes on the same path, measured on the build itself
(`tests/token_native.lean` lists every path and checks the units; with `--token-native shadow` every
handled run is checked against the sBPF run). A path is fixed by: how far the entrypoint's checks for
its two fast paths get (`entryOf`), how many accounts the general entrypoint reads, the instruction,
and the branches the instruction takes. Where the program compares two addresses that differ, the cost
depends on how far they agree; the native path handles only addresses that differ in their first byte,
which is every pair but one in 256.
-/

namespace Sbpf

def tokenProgramId : ByteArray := Base58.decode "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"
def nativeMintId : ByteArray := Base58.decode "So11111111111111111111111111111111111111112"
def incineratorId : ByteArray := Base58.decode "1nc1nerator11111111111111111111111111111111"

-- why the native path declined (`TokenRun.declined`; 0: it did not)
def declinedInstruction : UInt64 := 1   -- an instruction it does not cover
def declinedRepeat : UInt64 := 2        -- an account named twice
def declinedFails : UInt64 := 3         -- the program would fail
def declinedCompare : UInt64 := 4       -- two addresses that agree in their first byte but differ
def declinedMultisig : UInt64 := 5      -- an authority that may be a multisig
def declinedRule : UInt64 := 6          -- the runtime would refuse the change
def declinedUnits : UInt64 := 7         -- no units known for the path, or the budget would run out
def declinedRent : UInt64 := 8          -- the rent sysvar is missing or has an unusual threshold
def declinedOther : UInt64 := 9         -- keepImage, or anything else

/-- What the native path makes of one instruction. -/
structure TokenRun where
  declined : UInt64
  /-- the path taken: instruction (bits 0-7), entry (8-15, `entryOf`), accounts (16-23), branches (24-31) -/
  path : UInt64
  accounts : Array Account
  /-- whether the program sets return data, and the bytes -/
  sets : Bool
  returned : ByteArray
  deriving Inhabited

def TokenRun.no (why path : UInt64) : TokenRun := ⟨why, path, Array.emptyWithCapacity 0, false, ByteArray.empty⟩

/-- The account the instruction names `i`th (an empty one if there is none). -/
def metaAccount (accounts : Array Account) (metas : Array Meta) (i : Nat) : Account :=
  if h : i < metas.size then accountOf accounts metas[i].index else accountOf accounts notFound

def metaLen (accounts : Array Account) (metas : Array Meta) (i : Nat) : Nat := (metaAccount accounts metas i).data.size

def metaSigner (metas : Array Meta) (i : Nat) : Bool := if h : i < metas.size then metas[i].signer else false

/-- Whether the `i`th account is there and not a repeat of an earlier one. -/
def metaFresh (repeated : Array Bool) (i : Nat) : Bool := if h : i < repeated.size then !repeated[i] else false

/-- How far the entrypoint's checks for its fast paths get. They read the serialized input at fixed offsets:
for `TransferChecked` (4 accounts) the first account's length 165, the second not repeated and 82 long, the
third not repeated and 165 long, the fourth not repeated, then at least 10 bytes of data starting with 12;
for `Transfer` (3 accounts) the first 165 long, the second not repeated and 165 long, the third not repeated,
then at least 9 bytes of data starting with 3. 0 if the count is neither (no check passes); else the count
times 16 plus the number of checks that passed before one failed (all: the fast path is taken, 8 and 6). -/
def entryOf (accounts : Array Account) (metas : Array Meta) (repeated : Array Bool) (data : ByteArray) : UInt64 := Id.run do
  let n := metas.size
  if n % 256 == 4 then
    let checks := #[metaLen accounts metas 0 == 165, metaFresh repeated 1,
      metaLen accounts metas 1 == 82, metaFresh repeated 2, metaLen accounts metas 2 == 165, metaFresh repeated 3, data.size >= 10,
      data.size >= 1 && Wire.u8 data 0 == 12]
    let mut passed : UInt64 := 0
    for c in checks do
      if !c then
        return 64 + passed
      passed := passed + 1
    return 64 + passed
  if n % 256 == 3 then
    let checks := #[metaLen accounts metas 0 == 165, metaFresh repeated 1, metaLen accounts metas 1 == 165,
      metaFresh repeated 2, data.size >= 9, data.size >= 1 && Wire.u8 data 0 == 3]
    let mut passed : UInt64 := 0
    for c in checks do
      if !c then
        return 48 + passed
      passed := passed + 1
    return 48 + passed
  return 0

/-- Whether the entry is one of the two fast paths. -/
def fastEntry (entry : UInt64) : Bool := entry == 72 || entry == 54

/-- Two addresses that differ, compared as p-token compares them: the cost is the usual one only when they
differ in their first byte. -/
def differsEarly (a : ByteArray) (o : Nat) (b : ByteArray) (p : Nat) : Bool := Wire.u8 a o != Wire.u8 b p

/-- The rent-exempt minimum for `len` bytes as p-token works it out (`Rent::minimum_balance`), and the branch
it takes (0: threshold 1.0, 1: threshold 2.0); none for any other threshold (a float multiplication). -/
def tokenRent (m : Machine) (len : Nat) : Option (UInt64 × UInt64) :=
  let perByte := Wire.u64 m.sysvars.rent 0
  let threshold := Wire.u64 m.sysvars.rent 8
  let base := (128 + len).toUInt64 * perByte
  if m.sysvars.rent.size < 17 || (m.sysvars.missing >>> sysRent) &&& 1 == 1 then none
  else if threshold == 0x3FF0000000000000 then some (base, 0)
  else if threshold == 0x4000000000000000 then some (base * 2, 1)
  else none

/-- p-token's `validate_owner` for an authority that must be `expected` and must sign: none if it would
fail or the authority may be a multisig (355 bytes: then the native path declines). -/
def ownerCheck (expected : ByteArray) (eo : Nat) (authority : Account) (signed : Bool) : UInt64 :=
  if !(Wire.eqAt expected eo authority.key 0 32) then declinedFails
  else if authority.data.size == 355 then declinedMultisig
  else if !signed then declinedFails
  else 0

/-- A token account's state byte as `load` reads it: true for an initialized (1) or frozen (2) account. -/
def initialized (d : ByteArray) : Bool := d.size == 165 && (Wire.u8 d 108 == 1 || Wire.u8 d 108 == 2)

/-- A mint `load` accepts: 82 bytes, initialized. -/
def mintReady (d : ByteArray) : Bool := d.size == 82 && Wire.u8 d 45 == 1

@[inline] def put64 (d : ByteArray) (o : Nat) (v : UInt64) : ByteArray := storeAt d o 8 v

/-- The native run of p-token on `accounts`, given the instruction's `metas` and `data`: the accounts it
changes and the path it takes, or why it declines. `programId` is where the program is registered (the
runtime's rules about who may change what depend on it). The units are not looked at here. -/
def tokenPlan (m : Machine) (accounts : Array Account) (metas : Array Meta) (data : ByteArray) (programId : ByteArray) : TokenRun := Id.run do
  let n := metas.size
  let disc := if data.size >= 1 then Wire.u8 data 0 else 256
  let repeated := repeats metas
  for r in repeated do
    if r then
      return TokenRun.no declinedRepeat (if disc < 256 then disc else 255)
  let entry := entryOf accounts metas repeated data
  let path0 := (if disc < 256 then disc else 255) ||| (entry <<< 8) ||| ((min n 255).toUInt64 <<< 16)
  -- the accounts the program changes, by their place in `metas`
  let mut places : Array Nat := Array.emptyWithCapacity 3
  let mut after : Array Account := Array.emptyWithCapacity 3
  let mut variant : UInt64 := 0
  let mut sets := false
  let mut returned := ByteArray.empty
  if disc == 3 || disc == 12 then
    -- Transfer, TransferChecked
    let checked := disc == 12
    if n < (if checked then 4 else 3) || data.size < (if checked then 10 else 9) then
      return TokenRun.no declinedFails path0
    let amount := Wire.u64 data 1
    let srcAt := 0
    let dstAt := if checked then 2 else 1
    let authAt := if checked then 3 else 2
    let src := metaAccount accounts metas srcAt
    let dst := metaAccount accounts metas dstAt
    let auth := metaAccount accounts metas authAt
    -- (a transfer to the same account is declined above: it names the account twice)
    if !(src.data.size == 165 && Wire.u8 src.data 108 == 1) then
      return TokenRun.no declinedFails path0
    if !(dst.data.size == 165 && Wire.u8 dst.data 108 == 1) then
      return TokenRun.no declinedFails path0
    let have_ := Wire.u64 src.data 64
    if have_ < amount || !(Wire.eqAt src.data 0 dst.data 0 32) then
      return TokenRun.no declinedFails path0
    if checked then
      let mint := metaAccount accounts metas 1
      if !(Wire.eqAt mint.key 0 src.data 0 32) || !(mintReady mint.data) || Wire.u8 mint.data 44 != Wire.u8 data 9 then
        return TokenRun.no declinedFails path0
    let mut srcData := src.data
    if Wire.u8 src.data 72 == 1 then
      variant := variant ||| 1
      if Wire.eqAt src.data 76 auth.key 0 32 then
        variant := variant ||| 2
        let why := ownerCheck src.data 76 auth (metaSigner metas authAt)
        if why != 0 then
          return TokenRun.no why path0
        let delegated := Wire.u64 src.data 121
        if delegated < amount then
          return TokenRun.no declinedFails path0
        srcData := put64 srcData 121 (delegated - amount)
        if delegated == amount then
          variant := variant ||| 4
          srcData := storeAt srcData 72 1 0
      else
        if !(differsEarly src.data 76 auth.key 0) then
          return TokenRun.no declinedCompare path0
        let why := ownerCheck src.data 32 auth (metaSigner metas authAt)
        if why != 0 then
          return TokenRun.no why path0
    else
      let why := ownerCheck src.data 32 auth (metaSigner metas authAt)
      if why != 0 then
        return TokenRun.no why path0
    if amount == 0 then
      variant := variant ||| 8
      if src.owner != tokenProgramId || dst.owner != tokenProgramId then
        return TokenRun.no declinedFails path0
      if srcData != src.data then
        places := places.push srcAt
        after := after.push { src with data := srcData }
    else
      let dstHas := Wire.u64 dst.data 64
      if dstHas + amount < dstHas then
        return TokenRun.no declinedFails path0
      srcData := put64 srcData 64 (have_ - amount)
      let dstData := put64 dst.data 64 (dstHas + amount)
      if Wire.u8 src.data 109 == 1 then
        variant := variant ||| 16
        if src.lamports < amount || dst.lamports + amount < dst.lamports then
          return TokenRun.no declinedFails path0
        places := (places.push srcAt).push dstAt
        after := (after.push { src with data := srcData, lamports := src.lamports - amount }).push
          { dst with data := dstData, lamports := dst.lamports + amount }
      else
        places := (places.push srcAt).push dstAt
        after := (after.push { src with data := srcData }).push { dst with data := dstData }
  else if disc == 9 then
    -- CloseAccount
    if n < 3 then
      return TokenRun.no declinedFails path0
    let src := metaAccount accounts metas 0
    let dst := metaAccount accounts metas 1
    let auth := metaAccount accounts metas 2
    if !(initialized src.data) then
      return TokenRun.no declinedFails path0
    let native := Wire.u8 src.data 109 == 1
    if native then
      variant := variant ||| 1
    if !native && Wire.u64 src.data 64 != 0 then
      return TokenRun.no declinedFails path0
    let closer := Wire.u8 src.data 129 == 1
    if closer then
      variant := variant ||| 2
    -- (an account owned by the system program or the incinerator is closed by anyone, to the incinerator)
    if Wire.u8 src.data 32 == 0 || Wire.u8 src.data 32 == Wire.u8 incineratorId 0 then
      return TokenRun.no declinedCompare path0
    let why := if closer then ownerCheck src.data 133 auth (metaSigner metas 2) else ownerCheck src.data 32 auth (metaSigner metas 2)
    if why != 0 then
      return TokenRun.no why path0
    if dst.lamports + src.lamports < dst.lamports then
      return TokenRun.no declinedFails path0
    places := (places.push 0).push 1
    after := (after.push { src with lamports := 0, owner := systemProgram, data := ByteArray.empty }).push
      { dst with lamports := dst.lamports + src.lamports }
  else if disc == 17 then
    -- SyncNative, with the rent from the sysvar (not from a rent account)
    if n != 1 then
      return TokenRun.no (if n == 0 then declinedFails else declinedInstruction) path0
    let a := metaAccount accounts metas 0
    if a.owner != tokenProgramId then
      return TokenRun.no declinedFails path0
    match tokenRent m a.data.size with
    | none => return TokenRun.no declinedRent path0
    | some (reserve, branch) =>
      variant := branch
      if !(initialized a.data) || Wire.u8 a.data 109 != 1 || a.lamports < reserve then
        return TokenRun.no declinedFails path0
      places := places.push 0
      after := after.push { a with data := put64 (put64 a.data 113 reserve) 64 (a.lamports - reserve) }
  else if disc == 18 then
    -- InitializeAccount3
    if n < 2 || data.size < 33 then
      return TokenRun.no declinedFails path0
    let a := metaAccount accounts metas 0
    let mint := metaAccount accounts metas 1
    match tokenRent m a.data.size with
    | none => return TokenRun.no declinedRent path0
    | some (reserve, branch) =>
      variant := branch
      let native := Wire.eqAt mint.key 0 nativeMintId 0 32
      if !native && !(differsEarly mint.key 0 nativeMintId 0) then
        return TokenRun.no declinedCompare path0
      if a.data.size != 165 || Wire.u8 a.data 108 != 0 || a.lamports < reserve then
        return TokenRun.no declinedFails path0
      if !native && (mint.owner != tokenProgramId || !(mintReady mint.data)) then
        return TokenRun.no declinedFails path0
      let mut d := (data.extract 1 33).copySlice 0 (mint.key.copySlice 0 (storeAt a.data 108 1 1) 0 32) 32 32
      if native then
        variant := variant ||| 2
        d := put64 (put64 (storeAt d 109 1 1) 113 reserve) 64 (a.lamports - reserve)
      places := places.push 0
      after := after.push { a with data := d }
  else if disc == 21 then
    -- GetAccountDataSize
    if n < 1 then
      return TokenRun.no declinedFails path0
    let mint := metaAccount accounts metas 0
    if mint.owner != tokenProgramId || !(mintReady mint.data) then
      return TokenRun.no declinedFails path0
    sets := true
    returned := Wire.putU64 (ByteArray.emptyWithCapacity 8) 165
  else if disc == 22 then
    -- InitializeImmutableOwner: nothing to do for an account not yet initialized
    if n < 1 then
      return TokenRun.no declinedFails path0
    let a := metaAccount accounts metas 0
    if a.data.size != 165 || Wire.u8 a.data 108 != 0 then
      return TokenRun.no declinedFails path0
  else if disc == 7 || disc == 14 then
    -- MintTo, MintToChecked
    let checked := disc == 14
    if n < 3 || data.size < (if checked then 10 else 9) then
      return TokenRun.no declinedFails path0
    let amount := Wire.u64 data 1
    let mint := metaAccount accounts metas 0
    let dst := metaAccount accounts metas 1
    let auth := metaAccount accounts metas 2
    if !(dst.data.size == 165 && Wire.u8 dst.data 108 == 1) || Wire.u8 dst.data 109 == 1 then
      return TokenRun.no declinedFails path0
    if !(Wire.eqAt mint.key 0 dst.data 0 32) || !(mintReady mint.data) then
      return TokenRun.no declinedFails path0
    if checked && Wire.u8 mint.data 44 != Wire.u8 data 9 then
      return TokenRun.no declinedFails path0
    if Wire.u8 mint.data 0 != 1 then
      return TokenRun.no declinedFails path0
    let why := ownerCheck mint.data 4 auth (metaSigner metas 2)
    if why != 0 then
      return TokenRun.no why path0
    if amount == 0 then
      variant := variant ||| 8
      if mint.owner != tokenProgramId || dst.owner != tokenProgramId then
        return TokenRun.no declinedFails path0
    else
      let supply := Wire.u64 mint.data 36
      let dstHas := Wire.u64 dst.data 64
      if supply + amount < supply || dstHas + amount < dstHas then
        return TokenRun.no declinedFails path0
      places := (places.push 0).push 1
      after := (after.push { mint with data := put64 mint.data 36 (supply + amount) }).push
        { dst with data := put64 dst.data 64 (dstHas + amount) }
  else if disc == 8 || disc == 15 then
    -- Burn, BurnChecked
    let checked := disc == 15
    if n < 3 || data.size < (if checked then 10 else 9) then
      return TokenRun.no declinedFails path0
    let amount := Wire.u64 data 1
    let src := metaAccount accounts metas 0
    let mint := metaAccount accounts metas 1
    let auth := metaAccount accounts metas 2
    if !(src.data.size == 165 && Wire.u8 src.data 108 == 1) || !(mintReady mint.data) || Wire.u8 src.data 109 == 1 then
      return TokenRun.no declinedFails path0
    let have_ := Wire.u64 src.data 64
    if have_ < amount || !(Wire.eqAt mint.key 0 src.data 0 32) then
      return TokenRun.no declinedFails path0
    if checked && Wire.u8 mint.data 44 != Wire.u8 data 9 then
      return TokenRun.no declinedFails path0
    if Wire.u8 src.data 32 == 0 || Wire.u8 src.data 32 == Wire.u8 incineratorId 0 then
      return TokenRun.no declinedCompare path0
    let mut srcData := src.data
    if Wire.u8 src.data 72 == 1 then
      variant := variant ||| 1
      if Wire.eqAt src.data 76 auth.key 0 32 then
        variant := variant ||| 2
        let why := ownerCheck src.data 76 auth (metaSigner metas 2)
        if why != 0 then
          return TokenRun.no why path0
        let delegated := Wire.u64 src.data 121
        if delegated < amount then
          return TokenRun.no declinedFails path0
        srcData := put64 srcData 121 (delegated - amount)
        if delegated == amount then
          variant := variant ||| 4
          srcData := storeAt srcData 72 1 0
      else
        if !(differsEarly src.data 76 auth.key 0) then
          return TokenRun.no declinedCompare path0
        let why := ownerCheck src.data 32 auth (metaSigner metas 2)
        if why != 0 then
          return TokenRun.no why path0
    else
      let why := ownerCheck src.data 32 auth (metaSigner metas 2)
      if why != 0 then
        return TokenRun.no why path0
    if amount == 0 then
      variant := variant ||| 8
      if src.owner != tokenProgramId || mint.owner != tokenProgramId then
        return TokenRun.no declinedFails path0
      if srcData != src.data then
        places := places.push 0
        after := after.push { src with data := srcData }
    else
      let supply := Wire.u64 mint.data 36
      if supply < amount then
        return TokenRun.no declinedFails path0
      places := (places.push 0).push 1
      after := (after.push { src with data := put64 srcData 64 (have_ - amount) }).push
        { mint with data := put64 mint.data 36 (supply - amount) }
  else
    return TokenRun.no declinedInstruction path0
  let path := path0 ||| (variant <<< 24)
  -- what the runtime checks when the program is done (`runProgram`): each change must be one the program may make
  let mut out := accounts
  for hi : k in [0:places.size] do
    let i := places[k]'hi.upper
    if hm : i < metas.size then
      let mt := metas[i]
      let was := accountOf accounts mt.index
      let now := if ha : k < after.size then after[k] else was
      let why := changeError programId mt.writable was now.lamports now.owner now.data
      if why != "" then
        return TokenRun.no declinedRule path
      if ho : mt.index < out.size then
        out := out.set mt.index now ho
      else
        return TokenRun.no declinedOther path
  return ⟨0, path, out, sets, returned⟩

-- ------------------------------------------------------------------ units

-- The tables below are the units the build takes, measured by running it as sBPF on every path
-- `tests/token_native.lean` makes (each path's units are the sum of the three parts, on all 14,299 runs
-- that succeed there).

/-- Units of the general entrypoint reading `n` accounts, none repeated (`deserialize`), plus 1, indexed by `n`, for counts
other than 3 and 4 (whose units `tokenHeadUnits` gives with the checks before; 0: not measured). -/
def tokenReadTable : Array UInt64 := #[0, 1, 9, 0, 0, 38, 50, 58, 65, 73, 80, 88, 96, 103, 111, 118, 126, 134, 141, 149, 156, 164, 172]

/-- Units before the instruction itself: the entrypoint's checks for its fast paths (`entryOf`) and, off them, the
general entrypoint reading the `n` accounts; none if not measured. -/
def tokenHeadUnits (entry : UInt64) (n : Nat) : Option UInt64 :=
  if entry == 72 || entry == 54 then some 0
  else if entry == 48 then some 23
  else if entry == 50 then some 27
  else if entry == 52 then some 37
  else if entry == 64 then some 32
  else if entry == 66 then some 36
  else if entry == 68 then some 40
  else if entry == 71 then some 56
  else if entry != 0 then none
  else if h : n < tokenReadTable.size then (if tokenReadTable[n] == 0 then none else some (tokenReadTable[n] - 1))
  else none

def tokenOwn3 : Array UInt64 := #[107, 109, 0, 112, 0, 0, 0, 113, 118, 120, 0, 124, 0, 0, 0, 125, 114, 116, 0, 119, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0]
def tokenOwn3Fast : Array UInt64 := #[76, 78, 0, 81, 0, 0, 0, 82, 94, 96, 0, 99, 0, 0, 0, 100, 83, 85, 0, 88, 0, 0, 0, 89, 0, 0, 0, 0, 0, 0, 0, 0]
def tokenOwn7 : Array UInt64 := #[97, 0, 0, 0, 0, 0, 0, 0, 109, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def tokenOwn8 : Array UInt64 := #[104, 106, 0, 111, 0, 0, 0, 113, 122, 124, 0, 129, 0, 0, 0, 131, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def tokenOwn9 : Array UInt64 := #[91, 89, 90, 88, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def tokenOwn12 : Array UInt64 := #[143, 146, 0, 153, 0, 0, 0, 155, 156, 159, 0, 168, 0, 0, 0, 170, 151, 154, 0, 161, 0, 0, 0, 163, 0, 0, 0, 0, 0, 0, 0, 0]
def tokenOwn12Fast : Array UInt64 := #[105, 107, 0, 111, 0, 0, 0, 112, 122, 124, 0, 128, 0, 0, 0, 129, 112, 114, 0, 118, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0]
def tokenOwn14 : Array UInt64 := #[130, 0, 0, 0, 0, 0, 0, 0, 140, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def tokenOwn15 : Array UInt64 := #[111, 113, 0, 121, 0, 0, 0, 124, 133, 135, 0, 143, 0, 0, 0, 146, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def tokenOwn17 : Array UInt64 := #[201, 205, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def tokenOwn18 : Array UInt64 := #[225, 229, 221, 225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def tokenOwn21 : Array UInt64 := #[179, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def tokenOwn22 : Array UInt64 := #[37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Units of the instruction itself, by instruction, entry (fast or not) and branches (`TokenRun.path`); none if not
measured. -/
def tokenOwnUnits (disc : UInt64) (fast : Bool) (variant : UInt64) : Option UInt64 :=
  let table := 
    if disc == 3 && !fast then tokenOwn3
    else if disc == 3 && fast then tokenOwn3Fast
    else if disc == 7 && !fast then tokenOwn7
    else if disc == 8 && !fast then tokenOwn8
    else if disc == 9 && !fast then tokenOwn9
    else if disc == 12 && !fast then tokenOwn12
    else if disc == 12 && fast then tokenOwn12Fast
    else if disc == 14 && !fast then tokenOwn14
    else if disc == 15 && !fast then tokenOwn15
    else if disc == 17 && !fast then tokenOwn17
    else if disc == 18 && !fast then tokenOwn18
    else if disc == 21 && !fast then tokenOwn21
    else if disc == 22 && !fast then tokenOwn22
    else Array.emptyWithCapacity 0
  let v := variant.toNat
  if h : v < table.size then (if table[v] == 0 then none else some table[v]) else none

/-- The units of a path (`TokenRun.path`), if known. -/
def tokenUnits (path : UInt64) : Option UInt64 :=
  let disc := path &&& 0xFF
  let entry := (path >>> 8) &&& 0xFF
  let n := ((path >>> 16) &&& 0xFF).toNat
  let variant := path >>> 24
  match tokenHeadUnits entry n with
  | none => none
  | some head =>
    match tokenOwnUnits disc (fastEntry entry) variant with
    | none => none
    | some own => some (head + own)

-- ------------------------------------------------------------------ shadow

/-- `trace` with frame `i` noted as having run as `how` (`Frame.how`). -/
def tagFrame (trace : Array Frame) (i : Nat) (how : UInt64) : Array Frame :=
  if h : i < trace.size then trace.set i { trace[i] with how := how } h else trace

/-- How the sBPF run `ref` differs from the native one (its accounts, units, logs and return data), or `""`. -/
def tokenDiff (ref : State) (accounts : Array Account) (units : UInt64) (logs : Array String) (returnData : ByteArray) : String := Id.run do
  if ref.status != finished then
    return s!"the sBPF run failed (status {ref.status}, r0 {ref.r0}: {ref.detail}) where the native run succeeded"
  if ref.units != units then
    return s!"units: sBPF {ref.units}, native {units}"
  if ref.logs.size != logs.size then
    return s!"logs: sBPF {ref.logs.size} lines, native {logs.size}"
  for hi : i in [0:logs.size] do
    if h : i < ref.logs.size then
      if ref.logs[i] != logs[i]'hi.upper then
        return s!"log line {i} differs"
  if ref.returnData != returnData then
    return "return data"
  if ref.accounts.size != accounts.size then
    return "number of accounts"
  for hi : i in [0:accounts.size] do
    let a := accounts[i]'hi.upper
    let b := accountOf ref.accounts i
    if a.key != b.key || a.owner != b.owner || a.lamports != b.lamports || a.data != b.data || a.executable != b.executable then
      return s!"account {i} ({Base58.encode a.key}): sBPF {b.lamports} lamports, {b.data.size} bytes; native {a.lamports} lamports, {a.data.size} bytes"
  return ""

-- ------------------------------------------------------------------ counts

def countAt (counts : Array UInt64) (i : Nat) : UInt64 := if h : i < counts.size then counts[i] else 0

def countUp (counts : Array UInt64) (i : Nat) : Array UInt64 :=
  if h : i < counts.size then counts.set i (counts[i] + 1) h else counts

/-- Adds the frames of a transaction that ran p-token with `tokenNative` on (`Frame.how` not 0) to `counts`:
[0] instructions, [1] run natively (or both ways, the same), [2 + r] declined for reason r (`declined…`),
[18 + d] instructions with first byte d, [274 + d] of those run natively. -/
def tokenCount (counts0 : Array UInt64) (frames : Array Frame) : Array UInt64 := Id.run do
  let mut counts := counts0
  for f in frames do
    if f.how != 0 then
      if counts.size == 0 then
        counts := Array.replicate 530 0
      let code := f.how &&& 0xFF
      let disc := ((f.how >>> 16) &&& 0xFF).toNat
      let native := code == 1 || code == 2
      let why := if code == 3 then min ((f.how >>> 8) &&& 0xFF).toNat 15 else 0
      counts := countUp counts 0
      counts := countUp counts (18 + disc)
      if native then
        counts := countUp counts 1
        counts := countUp counts (274 + disc)
      else if code == 3 then
        counts := countUp counts (2 + why)
  return counts

/-- The `token native` line of a block (`tokenCount`). -/
def tokenLine (slot : UInt64) (counts : Array UInt64) : String := Id.run do
  let names := #["", "instruction", "repeat", "fails", "compare", "multisig", "rule", "units", "rent", "other"]
  let mut declined := ""
  for r in [1:16] do
    if countAt counts (2 + r) != 0 then
      declined := declined ++ s!" {if h : r < names.size then names[r] else toString r} {countAt counts (2 + r)}"
  let mut by_ := ""
  for d in [0:256] do
    if countAt counts (18 + d) != 0 then
      by_ := by_ ++ s!" {d}:{countAt counts (274 + d)}/{countAt counts (18 + d)}"
  return s!"token native: slot {slot}: {countAt counts 0} p-token instructions, {countAt counts 1} run natively; declined:{if declined == "" then " none" else declined}; by instruction (natively/all):{by_}"

end Sbpf
