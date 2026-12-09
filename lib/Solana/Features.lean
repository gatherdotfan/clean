import Solana.SbpfBase
import Encoding.Base58
import Double

/-!
# Features: the rules the chain has turned on

The chain's rules change by feature: a new rule ships switched off, and it is switched on for everyone in
the first block of an epoch once its feature account (owned by the Feature program, `00` then nothing)
has been created; that block rewrites the account to say when (`01` and the slot). This client follows
the chain the same way: it reads which features the accounts say are on, turns on the waiting ones where
Agave does, and asks the set whenever a rule depends on one.

`ids` lists every feature Agave 4.4.1 knows that mainnet had not turned on by 2026-11-30 (checked against
the chain): the other 255 it knows were on, and this client simply has their rules. Only features Agave
knows are ever turned on, so the list is part of what makes a bank hash. A set of features is a word:
bit `i` stands for the `i`-th of `ids`.

One feature goes by two keys: fast leader handover (`handover`). Agave 4.4 knows it by a placeholder no
one holds the key of, which only a cluster's genesis can turn on (the local cluster's: `deploy/local`);
Agave 4.5 by a key Anza's multisig holds (agave#17332, 2026-12-08), the one a real cluster would turn on.
Turned on at genesis, the placeholder makes a cluster whose blocks this client can follow. On no network
by 2026-12-09: on none of Agave's feature-gate schedules, and #17332 rekeyed it as not enabled anywhere.

The same change (agave#17332, in Agave 4.5.0 by #17335) gave 16 more of `ids` new keys, and Agave 4.5.0's
release candidate had given the big_mod_exp call and fast leader handover keys of their own before that:
Agave 4.4 knows each by the old key, Agave 4.5 only by the new. None was on on any network by 2026-12-09.
Each new key is among `ids` too (from 36 on), and `renamed` says which one the rules ask for (the old one;
for fast leader handover, Agave 4.5's): the set (`setOf`) and the slots (`slotOf`) count a feature on when
any of its keys is, so that every rule, and `missing`, asks for one key only. Each key's account is still
turned on by itself (`activate`), as the Agave that knows that key would.

`later` lists the features newer Agave knows (4.5.0, its release candidate, and master as of 2026-12-09)
that this client has no rules for at all: should one of their accounts be turned on, the executor stops
(`laterOn`), as it does for `missing`.
-/

namespace Features

def ids : Array String := #[
  "DT4n6ABDqs6w4bnfwrXT9rsprcPf6cdDga1egctaPkLC",   --  0 full inflation (devnet and testnet)
  "HTW2pSyErTj4BV6KBM9NZ9VBUJVxt7sacNWcf76wtzb3",   --  1 the sol_blake3 system call
  "zk1snxsc6Fh3wsGNbbHAJNHiJoYgF29mMnTSusGx5EJ",    --  2 the zk token proof program (a no-op)
  "8aXvSuopd1PUj7UhehfXJRg6619RHp8ZvwTyyJHdUYsj",   --  3 (nothing reads it)
  "9onWzzvCzNC2jfhxxeqRgs5q7nFAAKpCUvkj6T6GJK9i",   --  4 (nothing reads it)
  "9LZdXeKGeBV6hRLdxS1rHbHoEUsKqesCC2ZAPTPKJAbK",   --  5 128 accounts a transaction (a rule for blocks, not execution)
  "expH2ppKPW2ANEdEmAjfhSEcnBQJfmoX4FjuNpe9ttg",    --  6 the sol_big_mod_exp system call
  "EaQpmC6GtRssaZ3PCUM5YksGqUdMLeZ46BQXYtHYakDS",   --  7 (nothing reads it)
  "5TuppMutoyzhUSfuYdhgzD47F92GL1g89KpCZQKqedxP",   --  8 the sol_remaining_compute_units system call
  "LoaderV4WasAbandoned11111111111111111111111",    --  9 (no key exists for it)
  "zkNLP7EQALfC1TYeB3biDU7akDckj8iPkvh9y2Mt2K3",    -- 10 (nothing reads it)
  "zkiTNuzBKxrCLMKehzuQeKZyLtX2yvFcEKMML8nExU8",    -- 11 (nothing reads it)
  "chaie9S2zVfuxJKNRGkyTDokLwWxx6kD2ZLsqQHaDD8",    -- 12 (nothing reads it)
  "51VCKU5eV6mcTc9q9ArfWELU2CqDoi13hdAjr6fHMdtv",   -- 13 retransmitters' signatures checked (shreds only)
  "RfEcA95xnhuwooVAhUUksEJLZBF7xKCLuqrJoqk4Zph",    -- 14 (nothing reads it)
  "depVvnQ2UysGrhwdiwU42tCadZL8GcBb1i2GYhMopQv",    -- 15 legacy vote instructions (already refused under Alpenglow)
  "TestFeature11111111111111111111111111111111",    -- 16 (no key exists for it)
  "TestFeature21111111111111111111111111111111",    -- 17 (no key exists for it)
  "B8JJXCy5amZyWG9r7EnUYLwzXSXTxG7GZ1qZ1qggo83g",   -- 18 only sBPF v3 programs deployed
  "ExtendProgCheckedWi11BeDe1eted11111111111111",   -- 19 (no key exists for it)
  "6TkHkRmP7JZy1fdM6fg5uXn76wChQBWGokHBJzrLB3mj",   -- 20 programs call one another 8 deep, not 4
  "turbzzBJLGMJJikLvgCCJu9e1hTmfxwarrbLndYAsK5",    -- 21 Merkle proof sizes checked (shreds only)
  "rntCigrTppP5JdZz7K8TyN9sMzLdAcXp8SejYpVpX6D",    -- 22 rent: 2,575 lamports a byte
  "rntD7invRBswCAdKtRsh1G4psKjrPdS3BKqtnA78C7N",    -- 23 rent: 1,322
  "rntTjNZ9boq8owDxjGVFHPfWNQPDaKiM5JcjxmDGg47",    -- 24 rent: 696
  "Crbnc267wkJvFhYakqwWWX57sx5bkrftJLekzy6yWKLT",   -- 25 block revenue shared with stakers
  "VoteAccount1nitia1izeV211111111111111111111",    -- 26 (no key exists for it)
  "ptr9umikaeAS7ZBBp2fsfRhie16F1V2jCKA2y6gXNAK",    -- 27 accounts' addresses in a program's input
  "s512oDwgx8hjMnaQjXfqqrZroVj4HvC6TkN3iSSWXCh",    -- 28 the sol_sha512 system call
  "rnt8ZQpz2HYhX3DkYBDGjJS1a36mYq69oXka7JrhEdi",    -- 29 rent: back to 6,960
  "FExvq8oXh3wk3n4vDzLQUFhYWzbyiyhrKSQDmNfucoBN",   -- 30 fast leader handover (Agave 4.5's key)
  "FEEXbxUuKobtrt1qNK5pjtzbPQhsppBTrNNG74xu4mai",   -- 31 a fee payer that cannot pay makes a transaction a no-op
  "ddibiks7RHZR69QXYMCmk4EZNt6WckspTqEEWv6cS38",    -- 32 inflation falls twice as fast
  "RMsTKfD6hZnBhhNvgGBeKNrqCNkeoP3DYYxNtcuWtRg",    -- 33 stake that is neither active nor activating earns no reward
  "EhisBfVtGvEA8bVCVN5VMaYEaX6iTfoUrmcDi8LY7Kxy",   -- 34 an upgrade sizes the program's data to its code
  "FastLeaderHandover11111111111111111111111111",   -- 35 fast leader handover, as Agave 4.4 knows it (no key exists for it)
  -- the keys Agave 4.5 gave the ones above (`renamed`)
  "6CSztLtGqDRdqDK5j62DyUPoz3w1yQv2VyPhWvdjJaBF",   -- 36 = 1 the sol_blake3 system call
  "3f7zVRmqxhN9Ca76fdt5YiDzpKHoR1o2BzeoD5Wb8Uu9",   -- 37 = 2 the zk token proof program
  "52oCWo3U9di8LdfjYFfGqg3ZvaCMLo8QFWxCA1uzPrfc",   -- 38 = 3
  "AYZjUfsbjAnFmSAypngzFpYkHr6DbNU5WrJC6RXr6uDx",   -- 39 = 6 the sol_big_mod_exp system call
  "expHkkpN92z71GU7EwB7AXCy8Mz4kzDJFpGY1dZV9A7",    -- 40 = 6 (Agave 4.5.0's release candidate's key)
  "69bSxfXrYacbC6zCSf4D9iAqtyQsSVC2mRGbFV3q6Pkd",   -- 41 = 8 the sol_remaining_compute_units system call
  "91LeCvGYAknA55ebadzKF8FjkESpwcXzNiDg8oKYogSg",   -- 42 = 12
  "CLQ19gqzFSdHougKg3EQ7fRvajXrJWiqMQ4HAwzmDsHB",   -- 43 = 13
  "BpyAbnf4QeGuwZ4PWk7GLudMdwPYJdsfDVeJCQyj5gfG",   -- 44 = 14
  "56mCtPL5Lfedyzpt1P7MLNNVP1WkYLbKi9wGZKyw8r1b",   -- 45 = 15 legacy vote instructions
  "5mT3JqdhEGvkwQWJo7ZhdDyBybq4tQ4paVuy88EQbXUG",   -- 46 = 20 programs call one another 8 deep
  "4FHGMQnBFgEQWE9YVqPQq1gdNUNJGWUC2xkHRgaiQGx6",   -- 47 = 23 rent: 1,322
  "4u5Ax8mtSGzGSQsG1cX8XKpizhocnmUTTdZyuxUfKgME",   -- 48 = 24 rent: 696
  "BSJU9mabq6RAZb9cYsunqts1LfZ4Fp9GDAZxFWwevumX",   -- 49 = 25 block revenue shared with stakers
  "FKHykrPqQnrgc2NEmgRC3TTH62TAW7MkmHNmdcoL5CzM",   -- 50 = 29 rent: back to 6,960
  "2nMPTaaS3Y2DJAyfMxzYskvn3r16zduat8gHuDfhbgRf",   -- 51 = 31 a fee payer that cannot pay makes a transaction a no-op
  "3jcLEDNBGKmoMcr92WadR7ZWKHqX52im2V7vRrrStz7v",   -- 52 = 32 inflation falls twice as fast
  "FLh2kvwNhDNN6kkQrwdDQ4p5FrgdqxnwykgMUryABRwT"]   -- 53 = 30 fast leader handover (Agave 4.5.0's release candidate's key)

def fullInflation : Nat := 0
def blake3 : Nat := 1
def zkToken : Nat := 2
def bigModExp : Nat := 6
/-- a transaction may lock 128 accounts, not 64 (Agave's `increase_tx_account_lock_limit`) -/
def moreAccountLocks : Nat := 5
def remainingUnits : Nat := 8
def v3Only : Nat := 18
def cpiNesting8 : Nat := 20
def rent2575 : Nat := 22
def rent1322 : Nat := 23
def rent696 : Nat := 24
def revenueSharing : Nat := 25
def accountPointers : Nat := 27
def sha512 : Nat := 28
def rent6960 : Nat := 29
/-- a transaction naming a recent blockhash whose fee payer cannot pay is a no-op, not refused
(SIMD-0290, Agave's `relax_fee_payer_constraint`) -/
def relaxFeePayer : Nat := 31
def doubleDisinflation : Nat := 32
def inertStakes : Nat := 33
def programDataLength : Nat := 34
/-- Fast leader handover (SIMD-0337, Agave's `alpenglow_fast_leader_handover`): the first block of a window
may switch parents with an `UpdateParent` marker (`Solana.Block`); by Agave 4.5's key, and by Agave 4.4's -/
def fastLeaderHandover : Nat := 30
def fastLeaderHandover44 : Nat := 35

/-- In `Machine.withheld`: the vote program's custom commission collector (SIMD-0232), on mainnet, off. Then a
new identity also collects the block revenue, and the collector cannot be set. -/
def withheldCollector : Nat := 0

def bit (i : Nat) : UInt64 := (1 : UInt64) <<< i.toUInt64
def has (set : UInt64) (i : Nat) : Bool := (set >>> i.toUInt64) &&& 1 == 1

/-- Whether fast leader handover is on, by either of its keys. -/
def handover (set : UInt64) : Bool := has set fastLeaderHandover || has set fastLeaderHandover44

/-- The features Agave knows by more than one key: each other key's place in `ids`, and the place of the
one the rules ask for. -/
def renamed : Array (Nat × Nat) := #[
  (36, blake3), (37, zkToken), (38, 3), (39, bigModExp), (40, bigModExp), (41, remainingUnits), (42, 12),
  (43, 13), (44, 14), (45, 15), (46, cpiNesting8), (47, rent1322), (48, rent696), (49, revenueSharing),
  (50, rent6960), (51, relaxFeePayer), (52, doubleDisinflation), (35, fastLeaderHandover),
  (53, fastLeaderHandover)]

/-- `set`, with each feature on whose other key is. -/
def fold (set : UInt64) : UInt64 := Id.run do
  let mut out := set
  for r in renamed do
    if has set r.1 then
      out := out ||| bit r.2
  return out

/-- Rules this client does not have yet. Should the chain turn one of them on, the executor stops and says
which, rather than go on to a bank hash that differs. (The ones no key exists for cannot be turned on.)
Rent going back up to 6,960 is among them: then Agave tops up every sysvar it rewrites to the new minimum,
and books that to the supply (`Bank::adjust_sysvar_balance_for_rent`), which this client does not do.
(Each by all its keys: `fold` asks only for the one the rules ask for, and `names` says which key it was.) -/
def missing : UInt64 := Id.run do
  let own := bit revenueSharing ||| bit rent6960
    ||| bit 26 ||| bit 16
  let mut out := own
  for r in renamed do
    if has own r.2 then
      out := out ||| bit r.1
  return out

def program : ByteArray := Base58.decode "Feature111111111111111111111111111111111111"
def zkTokenProgram : ByteArray := Base58.decode "ZkTokenProof1111111111111111111111111111111"
def nativeLoader : ByteArray := Base58.decode "NativeLoader1111111111111111111111111111111"

/-- The features' addresses, in the order of `ids`. -/
def keys : Array ByteArray := Id.run do
  let mut out : Array ByteArray := Array.emptyWithCapacity ids.size
  for id in ids do
    out := out.push (Base58.decode id)
  return out

/-- What `slots` says of a feature that is off or waiting. (Not 0: a cluster can turn a feature on at its
genesis, slot 0, as Agave's `activated_at: Some(0)`.) -/
def off : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- The features that say when inflation started (Agave's `get_inflation_start_slot`): full inflation on
devnet and testnet (`ids[0]`); mainnet's full inflation, a vote for it and then the switch; and pico
inflation. Mainnet turned the last three on long ago (the switch in epoch 150), so they are not among `ids`. -/
def inflationKeys : Array ByteArray := #[
  Base58.decode "DT4n6ABDqs6w4bnfwrXT9rsprcPf6cdDga1egctaPkLC",
  Base58.decode "BzBBveUDymEYoYzcMWNQCx3cd4jQs7puaVFHLtsbB6fm",
  Base58.decode "7XRJcS5Ud5vxGB54JbK9N2vBZVwnwdBNeJW1ibRgD9gx",
  Base58.decode "4RWNif6C2WCNiKVW7otP4G7dkmkHGyKQWRpuZ1pxKU5m"]

/-- The feature that lowered how fast stake warms up and cools down, from 25% of the cluster's effective stake an
epoch to 9% (Agave's `reduce_stake_warmup_cooldown`). Mainnet turned it on long ago, so it is not among `ids`;
but the epoch it was turned on in still decides the rate of each earlier epoch a delegation's stake is worked
out through (`Epoch.rate`). -/
def warmupKey : ByteArray := Base58.decode "GwtDQBghCTBgmX2cpEGNPxTEBUTQRaDMGTr5qychdGMj"

/-- No slot: a feature that is not on. -/
def never : UInt64 := off

/-- When the `i`-th of `on` was turned on, or `never`. -/
def slotIn (on : Array (Option UInt64)) (i : Nat) : UInt64 :=
  if h : i < on.size then
    match on[i] with
    | some s => s
    | none => never
  else never

/-- The slot inflation was turned on at, from when each of `inflationKeys` was (`none`: it is not on):
the earliest full inflation on (mainnet's only once both its features are), else pico inflation, else
slot 0 (Agave's `get_inflation_start_slot`). -/
def inflationStart (on : Array (Option UInt64)) : UInt64 :=
  let full := min (slotIn on 0) (if slotIn on 1 != never then slotIn on 2 else never)
  if full != never then full else if slotIn on 3 != never then slotIn on 3 else 0

/-- The slot a feature's account says it was turned on at, if it says it was. -/
def activatedAt (a : Sbpf.Account) : Option UInt64 :=
  if a.owner == program && a.lamports != 0 && a.data.size >= 9 && Wire.u8 a.data 0 == 1 then some (Wire.u64 a.data 1) else none

/-- When each feature was turned on, as its account (one for each of `keys`, as it was at `slot`) says:
the slot, or `off` if it is off or waiting. -/
def slots (accounts : Array Sbpf.Account) (slot : UInt64) : Array UInt64 := Id.run do
  let mut out : Array UInt64 := Array.emptyWithCapacity accounts.size
  for a in accounts do
    let on := a.owner == program && a.lamports != 0 && a.data.size >= 9 && Wire.u8 a.data 0 == 1
    out := out.push (if on && Wire.u64 a.data 1 <= slot then Wire.u64 a.data 1 else off)
  return out

/-- The set of the features on, from `slots`: a feature is on when any of its keys is (`fold`). -/
def setOf (slots : Array UInt64) : UInt64 := Id.run do
  let mut set : UInt64 := 0
  for hi : i in [0:slots.size] do
    if slots[i]'hi.upper != off && i < 64 then
      set := set ||| bit i
  return fold set

/-- When the `i`-th feature was turned on, by `slots`: the earliest of its keys (`renamed`), or `off`. -/
def slotOf (slots : Array UInt64) (i : Nat) : UInt64 := Id.run do
  let mut at_ := if h : i < slots.size then slots[i] else off
  for r in renamed do
    if r.2 == i then
      let s := if h : r.1 < slots.size then slots[r.1] else off
      if s < at_ then at_ := s
  return at_

/-- The first block of an epoch (at `slot`) turns on every feature whose account is waiting: the slots
after, and each such account rewritten to say so (nothing else about it changes). -/
def activate (slots0 : Array UInt64) (accounts : Array Sbpf.Account) (slot : UInt64) : Array UInt64 × Array Sbpf.Account := Id.run do
  let mut slots := slots0
  let mut writes : Array Sbpf.Account := Array.emptyWithCapacity 2
  for hi : i in [0:accounts.size] do
    let a := accounts[i]'hi.upper
    let waiting := if hs : i < slots.size then slots[i]'hs == off else false
    if waiting && a.owner == program && a.lamports != 0 && a.data.size >= 9 && Wire.u8 a.data 0 == 0 then
      writes := writes.push { a with data := (Wire.putU64 (ByteArray.empty.push 1) slot).copySlice 0 a.data 0 9 }
      slots := if hs : i < slots.size then slots.set i slot hs else slots
  return (slots, writes)

/-- The features of `set`, by address: one on by another of its keys (`renamed`) by that key alone. -/
def names (set : UInt64) : String := Id.run do
  let mut out := ""
  for hi : i in [0:ids.size] do
    let mut byOther := false
    for r in renamed do
      if r.2 == i && has set r.1 then byOther := true
    if has set i && !byOther then
      out := out ++ (if out == "" then "" else ", ") ++ ids[i]'hi.upper
  return out

/-- Rent's lamports per byte once the features in `newly` are turned on together, or 0 if none of them
changes it: the lowest of the steps down, unless the return to 6,960 is among them. -/
def perByte (newly : UInt64) : UInt64 :=
  if has newly rent6960 then 6960 else if has newly rent696 then 696 else if has newly rent1322 then 1322
  else if has newly rent2575 then 2575 else 0

/-- The Rent sysvar at `perByte` lamports a byte: its data (the rate, the exemption threshold 1.0 and the
share burned, 50%), and at least the balance that exempts it. -/
def rentAt (old : Sbpf.Account) (perByte : UInt64) : Sbpf.Account :=
  let least := 145 * perByte
  { old with data := (Wire.putU64 (Wire.putU64 ByteArray.empty perByte) 0x3FF0000000000000).push 50,
             lamports := if old.lamports > least then old.lamports else least }

/-- Inflation (initial rate, terminal rate, taper, the foundation's share and its term, all doubles) as
the features leave it: full inflation sets the first three to 8%, 1.5% and 15% and the foundation's to
nothing; the doubled disinflation sets the taper to 30% and moves the initial rate so that the rate where
it was turned on is unchanged. Each applies as of when it was turned on, the later last (in the same epoch,
full inflation first; one `off` in `slots` does not apply). `year` is the time from inflation's start to the
start of the epoch in which the doubled disinflation was turned on, in years (a double). -/
def inflation (base : ByteArray) (slots : Array UInt64) (year : UInt64) : ByteArray := Id.run do
  let fullAt := slotOf slots fullInflation
  let doubleAt := slotOf slots doubleDisinflation
  let full := Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 ByteArray.empty
    0x3FB47AE147AE147B) 0x3F8EB851EB851EB8) 0x3FC3333333333333) 0) 0
  let mut out := base
  if fullAt != off && (doubleAt == off || fullAt <= doubleAt) then
    out := full
  if doubleAt != off then
    let tapered := Double.mul (Wire.u64 out 0) (Double.pow (Double.sub 0x3FF0000000000000 (Wire.u64 out 16)) year)
    let anchor := if tapered > Wire.u64 out 8 then tapered else Wire.u64 out 8
    let initial := Double.div anchor (Double.pow (Double.sub 0x3FF0000000000000 0x3FD3333333333333) year)
    out := (Wire.putU64 (Wire.putU64 (Wire.putU64 ByteArray.empty initial) (Wire.u64 out 8)) 0x3FD3333333333333) ++ out.extract 24 40
  if fullAt != off && doubleAt != off && fullAt > doubleAt then
    out := full
  return out

/-- Whether a system call is offered under `set`: three wait for their features. -/
def offered (set : UInt64) (id : UInt64) : Bool :=
  if id == Sbpf.sysBlake3 then has set blake3
  else if id == Sbpf.sysRemaining then has set remainingUnits
  else if id == Sbpf.sysSha512 then has set sha512
  else if id == Sbpf.sysBigModExp then has set bigModExp
  else true

/-- The hashes of the system calls a program being deployed may name (`Sbpf.parseWith`): Agave relocates
it against the system calls offered under `set`, less `sol_alloc_free_`, which programs deployed before
keep but new ones may not name. -/
def deployRegistry (set : UInt64) : Array UInt64 := Id.run do
  let mut hashes : Array UInt64 := #[]
  for name in Sbpf.syscallNames do
    let bytes := name.toUTF8
    if name != "sol_alloc_free_" && offered set (Sbpf.syscallId (bytes.push 0) 0) then
      hashes := hashes.push (Sbpf.murmur3 bytes)
  return hashes

/-- The features Agave 4.4 does not know that newer Agave does (4.5.0, the key its release candidate gave
it where that differs, and master, as of 2026-12-09), none of whose rules this client has: none on on any
network by 2026-12-09 (Agave's feature-gate schedule; agave#17332 rekeyed the 4.5 ones as not enabled
anywhere). Not among `ids`, so this client never turns one on itself: should one of their accounts be
turned on, the executor stops (`laterOn`) rather than go on to a bank hash that differs (the account's own
rewriting changes it, whatever the feature's rules). -/
def later : Array String := #[
  "eQawdFmPYtusoXybbD8yMAh2rK7ZtaFseYYTfeEvzK5", "s5o4YoA9zUrw9j4v335ncdG5PpznDBsrgM6CvUGrasA",    -- stricter shred validation
  "4nQLW3YLbGYpB4q5FHsG7q7HWin2JBJWkPcFdny8woc6", "HeqqMQXVqavmiJsGTEXgCMydzMEWiiQTAgbs9KVKJVww",  -- instruction trace overflow, early
  "4HTm1B9tzg93rPyNdTBuaYXGE23zKuLQgaKKXbjYG3rf", "UPbPFtaUVoKZuMEJsDxLfvCNuKavoVapghnzepr1e26",  -- loader v3 instruction data unbound
  "3CUTmmop2yyFh4EEib8VPtefzjxmaytx1ZBgG8cNHyYw", "r3r5hXFhEZLB2VCDXmUysuDZj4oMbtW8JRVUqvQSgqE",   -- input metadata in r3 and r5
  "9zGxwrbGA4BUxBPYFiwHWqGLG1D5W48SrT9V5PRBqMtv", "SeRjtX7Abiq5hQYbzdCny266oveDseHZh9tnrs2cdVC",   -- secp256r1 system calls
  "5wHPF2JdpG8rW9JLJmahXRDWs3sf1xu1ckotLMWnWEQ1", "Hh4mTuC2AVFALH78RjiL8Rih1CcLxXpm4ehXCJNsUei1",  -- one program runtime environment
  "Dv7YVfbXb3FLm5s4nK2KgU1V39D5tCPU8QGLVfn1L599", "63Zvc4ixE2NQsP1ef9R5AWQyty96BhRp7NiSuejUmXGM",  -- loader v3: prefunded program data
  "D7AQ88Bo1vGMrnWubZUe66MGHPdfH6irbSSrcCDrxA8C", "FCsQnd4V52NESBhVURWYSWBbmLFzgxEZVC2WngzHzp1u",  -- core BPF migrations' hashes checked
  "646WmqJeuJ8HTPyt7dZ6nVsYPGm2ZtF7gC6K9WWdFtMY", "5Ach9H8V5NCNDQg7Md6HnJmVttF3tzHwiWWucnnFd4jz",  -- loader v3: no ExtendProgram
  "CJytyQPpbdLUwqyDHdDYxWK4p8opzVd1mXS1gP5NZgAX", "7AzqUCKQjoCKhWDDHgEYkTY8iRwWtuuxHogcmx1UJzR8",  -- no floating point in inflation
  "7rRBtF8bufLcKdLQ4ZvGhtkSpxMXGs9EHSMavkkXAAqF", "pata6uFabFDejC1U7rpmFj9s1FhmiPyWk6D51U1ksx3",   -- the ATA program replaced by p-ATA
  "28mfE1G1NQXsPZCEFSUe2YdX35v3ZVSKvqZBKQfq7HFp", "8ZVMrzG6pPBREHMbHNyrErKJsXA7b1vg9e1iycSooCeY",  -- 96 accounts a version-1 transaction
  "GzNCNwQRTZdmHuhgfQ7PYFYX57Sd6Y2is1f5JeDDJTeZ", "inv2LMjJ1j8e5DB36ETnszFcmtYfRZGgk6oJzYr9zK8",   -- invoke_signed v2
  "iBRL9Qs3HzfcseQX3qveEVdSeWebqW9AT4UEoiTis1A", "iBRLacTyPUjZT3FbojPK8wVJmnaWzu3SiMktZxk4szT",   -- block limits at 200 ms: 60M, 70M,
  "iBRLJsQJEcYfkvGkwUQMNGZNq32FmKEJcSgPHRygwtc", "iBRLLdADRxQBWUjSKf2tSStb4H3JDckTNCBtp5ohh4i",   --   80M, 90M,
  "iBRLSB8aewZRgj8UNDerrC5uQfJwC5nrs2MYd5JDXtr",                                                    --   100M
  "u1288hz6VPRfZtyvENv3Y6vt9pZFVViPMkoouSB5Hkm",                                                    -- 128 accounts a version-1 transaction
  "H5hLYYo9dfybeLVAyD9zBAf7CdWSqi1MFR9gYba1tWFZ"]                                                   -- unregistered static system calls refused

/-- The addresses of `later`, in its order. -/
def laterKeys : Array ByteArray := Id.run do
  let mut out : Array ByteArray := Array.emptyWithCapacity later.size
  for id in later do
    out := out.push (Base58.decode id)
  return out

/-- Which of `later` the accounts (one for each of `laterKeys`) say are on, and, with `waiting`, are to be
turned on (as the first block of an epoch would turn them on), by address; "" if none. -/
def laterOn (accounts : Array Sbpf.Account) (waiting : Bool) : String := Id.run do
  let mut out := ""
  for hi : i in [0:accounts.size] do
    let a := accounts[i]'hi.upper
    let state := if a.data.size >= 9 then Wire.u8 a.data 0 else 2
    if a.owner == program && a.lamports != 0 && (state == 1 || (waiting && state == 0)) then
      let id := if h : i < later.size then later[i] else Base58.encode a.key
      out := out ++ (if out == "" then "" else ", ") ++ id
  return out

end Features
