import Solana.Bank

/-! The table the replay finds a block's changed accounts by (`touchedSlots`): it starts with 65536 places,
and a block may change more accounts than that. `Sbpf.accountLink` on a full table links nothing, so an
account would not be found and would be counted again; `Sbpf.accountLinkGrowing` doubles the table when
half full, so every account is found where it was put. -/

def acct (i : Nat) : Sbpf.Account := ⟨Sha256.hash (toString i).toUTF8, Sbpf.systemProgram, 1, ByteArray.empty, false⟩

/-- How many of `accounts` the table finds where they are. -/
def found (slots : Array UInt64) (accounts : Array Sbpf.Account) : Nat := Id.run do
  let mut n := 0
  for h : k in [0:accounts.size] do
    if Sbpf.accountAt slots accounts (accounts[k]'h.upper).key == k then
      n := n + 1
  return n

def main : IO Unit := do
  -- a fixed table, as the replay had it, here with 1024 places and 1500 accounts
  let mut fixed : Array UInt64 := Array.replicate 1024 0
  let mut small : Array Sbpf.Account := Array.emptyWithCapacity 1500
  for i in [0:1500] do
    let a := acct i
    fixed := Sbpf.accountLink fixed small a.key small.size
    small := small.push a
  IO.println s!"a fixed table of 1024 places, 1500 accounts: {found fixed small} found"
  -- the growing table, from the replay's 65536 places, with 70000 accounts (two doublings)
  let mut slots : Array UInt64 := Array.replicate 65536 0
  let mut accounts : Array Sbpf.Account := Array.emptyWithCapacity 70000
  for i in [0:70000] do
    let a := acct i
    slots := Sbpf.accountLinkGrowing slots accounts a.key
    accounts := accounts.push a
  IO.println s!"a growing table from 65536 places, 70000 accounts: {found slots accounts} found, {slots.size} places"
  -- an account linked again names its newer place, as `accountLink` does
  let again := acct 7
  slots := Sbpf.accountLinkGrowing slots accounts again.key
  accounts := accounts.push again
  IO.println s!"account 7 pushed again: found at {Sbpf.accountAt slots accounts again.key} of {accounts.size}"
