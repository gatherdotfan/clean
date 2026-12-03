//! The reference for tests/anchor.lean, tests/transaction.lean and tests/versions.lean.
//!
//! Runs the same instructions and transactions, on the same accounts at the
//! same addresses, on Agave's program runtime (through LiteSVM), and prints
//! the same report. `make oracle` builds this, runs it, and compares its
//! output with tests/expected/anchor.txt and tests/expected/transaction.txt,
//! which the Lean virtual machine must reproduce: results, fees, compute
//! units, logs and account contents.
//!
//! This file is built twice: by tests/oracle against Agave 3.1 and by
//! tests/oracle-next against Agave 4.3, which also runs sBPF v3 and, with
//! the BLS library the validators use, prints the report of tests/bls.lean,
//! and with their ZK library makes the proofs of tests/zkproof.lean and
//! checks them with Agave's proof program.
//!
//!     oracle anchor anchor_vault.so anchor_vault_v3.so
//!     oracle transaction sysvar_probe.so counter.so
//!     oracle versions sysvar_probe_v1.so sysvar_probe_v2.so ...
//!     oracle syscalls syscall_probe.so
//!     oracle-next bls
//!     oracle-next vote
//!     oracle-next memory memory_probe.so
//!     oracle-next zkproof tests/zkproofs.bin
//!     oracle-next zkproof-make FILE        (new proofs: a new fixture)
//!
//! Set ORACLE_RAW=1 to also print Agave's complete log, which shows how many
//! compute units each program consumed at each level of a call.

use {
    litesvm::LiteSVM,
    sha2::{Digest, Sha256},
    solana_account::Account,
    solana_address::{address, Address},
    solana_instruction::{account_meta::AccountMeta, error::InstructionError, Instruction},
    solana_keypair::Keypair,
    solana_message::{v0, AddressLookupTableAccount, Message, VersionedMessage},
    solana_signer::Signer,
    solana_transaction::{versioned::VersionedTransaction, Transaction, TransactionError},
};

const TOKEN: Address = address!("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const ASSOCIATED_TOKEN: Address = address!("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
const SYSTEM: Address = address!("11111111111111111111111111111111");
const VAULT_PROGRAM: Address = address!("7Ygt9ghxooFNu4aH8TbsNpvXVTZUxQx45Dm6dvYQHKYJ");

fn hash(name: &str) -> [u8; 32] {
    Sha256::digest(name.as_bytes()).into()
}

/// Anchor names an instruction by the first 8 bytes of sha256("global:<name>").
fn instruction_data(name: &str, amount: Option<u64>) -> Vec<u8> {
    let mut data = hash(&format!("global:{name}"))[..8].to_vec();
    if let Some(amount) = amount {
        data.extend_from_slice(&amount.to_le_bytes());
    }
    data
}

fn token_balance(svm: &LiteSVM, account: &Address) -> u64 {
    u64::from_le_bytes(svm.get_account(account).unwrap().data[64..72].try_into().unwrap())
}

/// Sends one instruction and prints how it went, the way tests/anchor.lean does.
fn run(svm: &mut LiteSVM, label: &str, payer: &Keypair, signers: &[&Keypair], ix: Instruction) {
    let message = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(signers, message, svm.latest_blockhash());
    let (outcome, units, logs) = match svm.send_transaction(tx) {
        Ok(meta) => ("success".to_string(), meta.compute_units_consumed, meta.logs),
        Err(failed) => {
            let why = match failed.err {
                TransactionError::InstructionError(_, InstructionError::Custom(code)) => format!("custom error {code}"),
                TransactionError::InstructionError(_, other) => format!("{other:?}"),
                other => format!("{other:?}"),
            };
            (why, failed.meta.compute_units_consumed, failed.meta.logs)
        }
    };
    println!("{label}: {outcome}, {units} units");
    for line in logs {
        if std::env::var_os("ORACLE_RAW").is_some() {
            println!("  raw: {line}");
        }
        if let Some(text) = line.strip_prefix("Program log: ") {
            println!("  log: {text}");
        } else if let Some(data) = line.strip_prefix("Program data: ") {
            println!("  log: data: {data}");
        }
    }
    svm.expire_blockhash();
}

fn anchor(program: &str) {
    let bytes = std::fs::read(program).unwrap();
    if bytes[48] != 0 {
        println!("the same program compiled for sBPF v{}:", bytes[48]);
    }
    let mut svm = LiteSVM::new();
    svm.add_program(VAULT_PROGRAM, &std::fs::read(program).unwrap()).unwrap();

    let owner = Keypair::new_from_array(hash("owner"));
    let stranger = Keypair::new_from_array(hash("stranger"));
    svm.airdrop(&owner.pubkey(), 10_000_000_000).unwrap();
    svm.airdrop(&stranger.pubkey(), 10_000_000_000).unwrap();

    // a mint with 6 decimals and 5,000,000 units in existence, all held by the owner
    let mint = Address::new_from_array(hash("mint"));
    let mut data = vec![1, 0, 0, 0];
    data.extend_from_slice(owner.pubkey().as_ref());
    data.extend_from_slice(&5_000_000u64.to_le_bytes());
    data.extend_from_slice(&[6, 1]);
    data.resize(82, 0);
    svm.set_account(mint, Account { lamports: 10_000_000, data, owner: TOKEN, ..Default::default() }).unwrap();

    let owner_tokens = Address::new_from_array(hash("owner tokens"));
    let mut data = mint.as_ref().to_vec();
    data.extend_from_slice(owner.pubkey().as_ref());
    data.extend_from_slice(&5_000_000u64.to_le_bytes());
    data.resize(108, 0);
    data.push(1);
    data.resize(165, 0);
    svm.set_account(owner_tokens, Account { lamports: 10_000_000, data, owner: TOKEN, ..Default::default() }).unwrap();

    let (vault, bump) = Address::find_program_address(&[b"vault", mint.as_ref(), owner.pubkey().as_ref()], &VAULT_PROGRAM);
    let (vault_tokens, _) = Address::find_program_address(&[vault.as_ref(), TOKEN.as_ref(), mint.as_ref()], &ASSOCIATED_TOKEN);
    println!("owner {}", owner.pubkey());
    println!("vault {vault} (bump {bump})");
    println!("vault tokens {vault_tokens}");

    // 1. initialize: the vault's state account and its token account come into being
    let initialize = Instruction {
        program_id: VAULT_PROGRAM,
        accounts: vec![
            AccountMeta::new(owner.pubkey(), true),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault, false),
            AccountMeta::new(vault_tokens, false),
            AccountMeta::new_readonly(TOKEN, false),
            AccountMeta::new_readonly(ASSOCIATED_TOKEN, false),
            AccountMeta::new_readonly(SYSTEM, false),
        ],
        data: instruction_data("initialize", None),
    };
    run(&mut svm, "initialize", &owner, &[&owner], initialize.clone());
    let state = svm.get_account(&vault).unwrap();
    println!("  vault: {} bytes, {} lamports, owned by the vault program: {}", state.data.len(), state.lamports, state.owner == VAULT_PROGRAM);
    let tokens = svm.get_account(&vault_tokens).unwrap();
    println!("  vault tokens: {} bytes, {} lamports, owned by the token program: {}", tokens.data.len(), tokens.lamports, tokens.owner == TOKEN);
    // a second time must fail: the accounts already exist
    run(&mut svm, "initialize again", &owner, &[&owner], initialize);

    let transfer = |name: &str, amount: u64, signer: &Keypair| Instruction {
        program_id: VAULT_PROGRAM,
        accounts: vec![
            AccountMeta::new_readonly(signer.pubkey(), true),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault, false),
            AccountMeta::new(vault_tokens, false),
            AccountMeta::new(owner_tokens, false),
            AccountMeta::new_readonly(TOKEN, false),
        ],
        data: instruction_data(name, Some(amount)),
    };
    let report = |svm: &LiteSVM| {
        let recorded = u64::from_le_bytes(svm.get_account(&vault).unwrap().data[72..80].try_into().unwrap());
        println!("  vault holds {}, owner holds {}, recorded {recorded}", token_balance(svm, &vault_tokens), token_balance(svm, &owner_tokens));
    };

    // 2. deposit: the owner signs the token transfer
    run(&mut svm, "deposit 1500000", &owner, &[&owner], transfer("deposit", 1_500_000, &owner));
    report(&svm);
    // 3. withdraw: the vault signs, with the seeds of its address
    run(&mut svm, "withdraw 400000", &owner, &[&owner], transfer("withdraw", 400_000, &owner));
    report(&svm);
    // 4. more than the vault holds: the program refuses
    run(&mut svm, "withdraw 2000000", &owner, &[&owner], transfer("withdraw", 2_000_000, &owner));
    report(&svm);
    // 5. somebody else: Anchor's account checks refuse
    run(&mut svm, "withdraw by a stranger", &stranger, &[&stranger], transfer("withdraw", 1, &stranger));
    report(&svm);
}

// ------------------------------------------------------------ transactions

const COMPUTE_BUDGET: Address = address!("ComputeBudget111111111111111111111111111111");
const ED25519: Address = address!("Ed25519SigVerify111111111111111111111111111");

fn budget(tag: u8, value: u64, width: usize) -> Instruction {
    let mut data = vec![tag];
    data.extend_from_slice(&value.to_le_bytes()[..width]);
    Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data }
}
fn unit_limit(units: u32) -> Instruction { budget(2, units as u64, 4) }
fn unit_price(micro_lamports: u64) -> Instruction { budget(3, micro_lamports, 8) }
fn heap_frame(bytes: u32) -> Instruction { budget(1, bytes as u64, 4) }

fn transfer(from: &Address, to: &Address, lamports: u64) -> Instruction {
    let mut data = 2u32.to_le_bytes().to_vec();
    data.extend_from_slice(&lamports.to_le_bytes());
    Instruction { program_id: SYSTEM, accounts: vec![AccountMeta::new(*from, true), AccountMeta::new(*to, false)], data }
}

fn create_account(from: &Address, new: &Address, lamports: u64, space: u64, owner: &Address) -> Instruction {
    let mut data = 0u32.to_le_bytes().to_vec();
    data.extend_from_slice(&lamports.to_le_bytes());
    data.extend_from_slice(&space.to_le_bytes());
    data.extend_from_slice(owner.as_ref());
    Instruction { program_id: SYSTEM, accounts: vec![AccountMeta::new(*from, true), AccountMeta::new(*new, true)], data }
}

/// An instruction for the Ed25519 program: check `signer`'s signature of `message`.
/// `claimed` is the message the instruction says was signed.
fn ed25519(signer: &Keypair, message: &[u8], claimed: &[u8]) -> Instruction {
    let mut data = vec![1u8, 0];
    for field in [48u16, u16::MAX, 16, u16::MAX, 112, claimed.len() as u16, u16::MAX] {
        data.extend_from_slice(&field.to_le_bytes());
    }
    data.extend_from_slice(signer.pubkey().as_ref());
    data.extend_from_slice(signer.sign_message(message).as_ref());
    data.extend_from_slice(claimed);
    Instruction { program_id: ED25519, accounts: vec![], data }
}

/// An Ed25519 instruction with some of its bytes replaced, each patch an
/// offset and the bytes to put there: two things wrong at once show which
/// one the program checks first.
fn patched(mut ix: Instruction, patches: &[(usize, &[u8])]) -> Instruction {
    for (at, bytes) in patches {
        ix.data[*at..*at + bytes.len()].copy_from_slice(bytes);
    }
    ix
}

/// 32 bytes that are not an Ed25519 point (y = 2 has no x).
const NOT_A_POINT: [u8; 32] = {
    let mut key = [0u8; 32];
    key[0] = 2;
    key
};

struct Chain {
    svm: LiteSVM,
    payer: Keypair,
    alice: Keypair,
}

impl Chain {
    /// Sends a transaction and prints what happened, the way tests/transaction.lean does.
    fn send(&mut self, label: &str, tx: impl Into<VersionedTransaction>) {
        let tx: VersionedTransaction = tx.into();
        let signature = tx.signatures[0];
        let (outcome, fee, units, logs) = match self.svm.send_transaction(tx) {
            Ok(meta) => ("success".to_string(), meta.fee, meta.compute_units_consumed, meta.logs),
            Err(failed) => (format!("{:?}", failed.err), failed.meta.fee, failed.meta.compute_units_consumed, failed.meta.logs),
        };
        println!("{label}: {outcome}, fee {fee}, {units} units");
        println!("  signature {signature}");
        for line in logs {
            if std::env::var_os("ORACLE_RAW").is_some() {
                println!("  raw: {line}");
            }
            if let Some(text) = line.strip_prefix("Program log: ") {
                println!("  log: {text}");
            } else if let Some(data) = line.strip_prefix("Program data: ") {
                println!("  log: data: {data}");
            }
        }
        println!("  payer {}, alice {}", self.balance(&self.payer.pubkey()), self.balance(&self.alice.pubkey()));
    }

    fn balance(&self, address: &Address) -> u64 {
        self.svm.get_balance(address).unwrap_or(0)
    }

    fn build(&self, payer: &Keypair, signers: &[&Keypair], instructions: &[Instruction]) -> Transaction {
        Transaction::new(signers, Message::new(instructions, Some(&payer.pubkey())), self.svm.latest_blockhash())
    }

    /// A transaction paid for and signed by the usual payer alone.
    fn run(&mut self, label: &str, instructions: &[Instruction]) {
        let tx = self.build(&self.payer, &[&self.payer], instructions);
        self.send(label, tx);
    }
}

fn transaction(probe_so: &str, counter_so: &str) {
    let probe = Address::new_from_array(hash("sysvar probe"));
    let counter = Address::new_from_array(hash("counter program"));
    let mut svm = LiteSVM::new().with_precompiles();
    svm.add_program(probe, &std::fs::read(probe_so).unwrap()).unwrap();
    svm.add_program(counter, &std::fs::read(counter_so).unwrap()).unwrap();
    let wallet = |lamports| Account { lamports, owner: SYSTEM, ..Default::default() };
    let payer = Keypair::new_from_array(hash("payer"));
    let alice = Keypair::new_from_array(hash("alice"));
    let bob = Keypair::new_from_array(hash("bob"));
    let poor = Keypair::new_from_array(hash("poor"));
    let nobody = Keypair::new_from_array(hash("nobody"));
    svm.set_account(payer.pubkey(), wallet(10_000_000_000)).unwrap();
    svm.set_account(alice.pubkey(), wallet(2_000_000_000)).unwrap();
    svm.set_account(poor.pubkey(), wallet(3_000)).unwrap();
    println!("blockhash {}", svm.latest_blockhash());
    let mut chain = Chain { svm, payer, alice };
    let payer = chain.payer.pubkey();
    let alice = chain.alice.pubkey();
    let probe_ix = |mode: u8, accounts: Vec<AccountMeta>| Instruction { program_id: probe, accounts, data: vec![mode] };
    let counter_ix = |data: Vec<u8>| Instruction { program_id: counter, accounts: vec![AccountMeta::new(bob.pubkey(), false)], data };
    let sysvar = |name: &str| AccountMeta::new_readonly(name.parse::<Address>().unwrap(), false);
    let instructions_sysvar = "Sysvar1nstructions1111111111111111111111111";

    // fees: 5,000 lamports per signature, plus the price offered per compute unit of the limit
    chain.run("transfer, with a priority fee", &[unit_limit(300_000), unit_price(2_500), transfer(&payer, &alice, 1_000_000_000)]);

    // the sysvars, as a program sees them
    chain.run("sysvars by system call", &[probe_ix(0, vec![])]);
    chain.run("sysvars by address", &[probe_ix(3, vec![])]);
    chain.run("sysvar accounts", &[unit_limit(1_400_000), probe_ix(1, vec![
        sysvar("SysvarC1ock11111111111111111111111111111111"),
        sysvar("SysvarEpochSchedu1e111111111111111111111111"),
        sysvar("SysvarEpochRewards1111111111111111111111111"),
        sysvar("SysvarFees111111111111111111111111111111111"),
        sysvar("SysvarLastRestartS1ot1111111111111111111111"),
        sysvar("SysvarRecentB1ockHashes11111111111111111111"),
        sysvar("SysvarRent111111111111111111111111111111111"),
        sysvar("SysvarS1otHashes111111111111111111111111111"),
        sysvar("SysvarS1otHistory11111111111111111111111111"),
        sysvar("SysvarStakeHistory1111111111111111111111111"),
        sysvar(instructions_sysvar),
    ])]);
    chain.run("a program reads its own transaction", &[unit_price(1), transfer(&payer, &alice, 5_000),
        probe_ix(2, vec![sysvar(instructions_sysvar)])]);

    // several instructions, two signers: create an account, hand it to the counter program, count twice
    let count = |chain: &Chain| match chain.svm.get_account(&bob.pubkey()) {
        Some(account) => println!("  count {}", u64::from_le_bytes(account.data[..8].try_into().unwrap())),
        None => println!("  the counter account does not exist"),
    };
    let tx = chain.build(&chain.payer, &[&chain.payer, &bob], &[create_account(&payer, &bob.pubkey(), 946_560, 8, &counter),
        counter_ix(vec![0]), counter_ix(vec![1]), counter_ix(vec![1])]);
    chain.send("create an account and count twice", tx);
    count(&chain);

    // all or nothing: the third instruction overflows, so the transfer and the first count are undone. The fee is not.
    let mut overflow = vec![2u8];
    overflow.extend_from_slice(&u64::MAX.to_le_bytes());
    chain.run("the last instruction fails", &[transfer(&payer, &alice, 7), counter_ix(vec![1]), counter_ix(overflow)]);
    count(&chain);

    // rent: an account may not be left with a balance too small to keep it alive
    chain.run("leaves an account below the rent minimum", &[transfer(&payer, &Address::new_from_array(hash("pauper")), 1_000)]);

    // the Ed25519 program: signatures checked by the runtime, visible to programs through the Instructions sysvar
    let signed = ed25519(&chain.alice, b"hello", b"hello");
    chain.run("a signature checked by the runtime", &[signed, probe_ix(2, vec![sysvar(instructions_sysvar)])]);
    let forged = ed25519(&chain.alice, b"hello", b"jello");
    chain.run("a signature that does not match", &[forged, transfer(&payer, &alice, 9)]);
    // two faults in one signature: the error is the one Agave checks first
    // (the key is at 16, the signature at 48, its last byte at 111; the key's offset is at 6, the message's at 10)
    let signed = ed25519(&chain.alice, b"hello", b"hello");
    chain.run("a signature with its top bits set, and its key out of range",
        &[patched(signed.clone(), &[(111, &[0xFF]), (6, &[0xF0, 0xFF])]), transfer(&payer, &alice, 9)]);
    chain.run("a key that is not a point, and the message out of range",
        &[patched(signed.clone(), &[(16, &NOT_A_POINT), (10, &[0xF0, 0xFF])]), transfer(&payer, &alice, 9)]);
    chain.run("a signature with its top bits set, and a key that is not a point",
        &[patched(signed, &[(111, &[0xFF]), (16, &NOT_A_POINT)]), transfer(&payer, &alice, 9)]);

    // the compute budget
    chain.run("the same budget instruction twice", &[unit_limit(1_000), unit_limit(2_000), transfer(&payer, &alice, 11)]);
    chain.run("a heap size that is not allowed", &[heap_frame(1_000), probe_ix(0, vec![])]);
    chain.run("a bigger heap costs units", &[heap_frame(65_536), probe_ix(0, vec![])]);
    chain.run("a budget the program exceeds", &[unit_limit(2_000), probe_ix(0, vec![])]);
    chain.run("a budget too small for a transfer", &[unit_limit(200), transfer(&payer, &alice, 13)]);
    chain.run("a budget of nothing", &[unit_limit(0), transfer(&payer, &alice, 15)]);

    // who pays
    let tx = chain.build(&nobody, &[&nobody], &[transfer(&nobody.pubkey(), &alice, 1)]);
    chain.send("a payer that does not exist", tx);
    let tx = chain.build(&poor, &[&poor], &[transfer(&poor.pubkey(), &alice, 1)]);
    chain.send("a payer that cannot afford the fee", tx);
    let mut tx = chain.build(&chain.payer, &[&chain.payer], &[transfer(&payer, &alice, 17)]);
    let mut bytes: [u8; 64] = tx.signatures[0].into();
    bytes[0] ^= 1;
    tx.signatures[0] = bytes.into();
    chain.send("a signature that was tampered with", tx);

    // an account emptied by a transaction ceases to exist
    let all = chain.balance(&alice);
    let tx = chain.build(&chain.payer, &[&chain.payer, &chain.alice], &[transfer(&alice, &payer, all)]);
    chain.send("alice sends everything she has", tx);
    println!("  alice exists: {}", chain.svm.get_account(&alice).is_some());
}

/// `tests/programs/syscall_probe.so`, once for each thing it can do: what Agave's runtime makes of the
/// system calls' limits, of buffers that overlap, of pointers that are not aligned, of the memory below
/// and between a program's read-only sections, and of calls into programs that may not be called.
fn syscalls(file: &str) {
    const INPUT: u64 = 0x4_0000_0000;
    const MODES: &[&str] = &[
        "logs a message", "logs bytes that are not UTF-8", "logs UTF-8 of two and three bytes",
        "derives an address from 16 seeds", "derives an address from 17 seeds", "derives an address from a seed of 33 bytes",
        "finds an address from 17 seeds", "logs 64 fields of data", "logs 65 fields of data",
        "copies 8 bytes onto themselves shifted by one", "copies 8 bytes to just after themselves",
        "moves 8 bytes onto themselves shifted by one", "gets return data into a buffer that overlaps the program id",
        "finds an address, with the bump inside the address", "finds an address from one seed",
        "gets the clock to an address that is not aligned", "derives an address, with the seeds at an address that is not aligned",
        "reads the first byte of the read-only region", "reads a byte between the code and the constants",
        "reads the byte after the constants", "calls the upgradeable loader to write a buffer",
        "calls the upgradeable loader to upgrade", "calls the second BPF loader",
        "calls the system program with 10,240 bytes of data", "calls the system program with 10,241 bytes of data",
        "gets the rent to an address that is not aligned",
        "gets the epoch rewards to an address aligned to 8 but not 16",
        "gets the epoch rewards to an address aligned to 16",
        "gets the epoch schedule to an address that is not aligned",
        "gets the last restart slot to an address that is not aligned",
        "compares memory, with the result at an address not aligned to 4",
        "logs data, with the fields at an address that is not aligned",
        "computes a modular power, with its parameters at an address that is not aligned",
        "hashes with Poseidon, with the inputs at an address that is not aligned",
        "hashes with SHA-256, with the inputs at an address that is not aligned",
        "calls the system program, with the instruction at an address that is not aligned",
        "calls the system program, with the signers' seeds at an address that is not aligned",
        "calls the system program, with its accounts at an address that is not aligned",
        "calls the deprecated BPF loader",
        "calls the native loader",
        "calls the upgradeable loader to close an account",
        "calls the upgradeable loader to set an authority, checked",
        "calls the upgradeable loader to extend a program, checked",
        "calls the upgradeable loader with no data",
        "calls the Ed25519 precompile",
        "calls the secp256k1 precompile",
        "calls the secp256r1 precompile",
        "calls the fourth loader",
        "divides by zero, with the divisor in a register",
        "calls through a register to an address outside the code",
        "calls itself through a register until the calls are too deep",
        "calls a system call that does not exist",
        "calls the system program with a true view of an account",
        "calls the system program with a view whose key is a copy",
        "calls the system program with a view whose owner is a copy",
        "calls the system program with a view whose balance is a copy",
        "calls the system program with a view whose data is a copy",
        "calls the system program with a view that says the data is longer than it may grow",
        "calls the system program with its views in read-only memory",
        "calls the system program with its views in the instruction's data",
        "calls the system program from Rust with a true view of an account",
        "calls the system program from Rust with a second view whose cells are at address 0",
        "calls the system program from Rust with a view whose data cell points at a copy",
        "calls itself, which is not one of its accounts",
        "gets the instruction before it, with the header at an address that is not aligned",
        "gets the instruction before it, with the header at an address that is aligned",
    ];
    let probe = Address::new_from_array(hash("syscall probe"));
    let mut svm = LiteSVM::new();
    svm.add_program(probe, &std::fs::read(file).unwrap()).unwrap();
    let wallet = |lamports| Account { lamports, owner: SYSTEM, ..Default::default() };
    let payer = Keypair::new_from_array(hash("payer"));
    let alice = Keypair::new_from_array(hash("alice"));
    svm.set_account(payer.pubkey(), wallet(10_000_000_000)).unwrap();
    svm.set_account(alice.pubkey(), wallet(2_000_000_000)).unwrap();
    println!("blockhash {}", svm.latest_blockhash());
    let mut chain = Chain { svm, payer, alice };
    // from mode 52 the probe is given alice, writable, and the system program; mode 59 also carries an account view of her in its data;
    // from mode 64 an instruction of mode 0 comes first
    let alice_key = chain.alice.pubkey();
    for (mode, does) in MODES.iter().enumerate() {
        let accounts = if mode >= 52 {
            vec![AccountMeta::new(alice_key, false), AccountMeta::new_readonly(SYSTEM, false)]
        } else {
            vec![]
        };
        let mut data = vec![mode as u8];
        if mode == 59 {
            data.extend_from_slice(&[0; 7]);
            for word in [INPUT + 16, INPUT + 80, 0, INPUT + 96, INPUT + 48, 0, 0x100] {
                data.extend_from_slice(&u64::to_le_bytes(word));
            }
        }
        let call = Instruction { program_id: probe, accounts, data };
        if mode >= 64 {
            // from mode 64 the probe looks at the instruction before it: one of mode 0
            chain.run(does, &[Instruction { program_id: probe, accounts: vec![], data: vec![0] }, call]);
        } else {
            chain.run(does, &[call]);
        }
    }
}

/// The same program compiled for several versions of sBPF: each must load and
/// behave the same, at its own cost in compute units.
fn versions(files: &[String]) {
    let mut svm = LiteSVM::new();
    let wallet = |lamports| Account { lamports, owner: SYSTEM, ..Default::default() };
    let payer = Keypair::new_from_array(hash("payer"));
    let alice = Keypair::new_from_array(hash("alice"));
    svm.set_account(payer.pubkey(), wallet(10_000_000_000)).unwrap();
    svm.set_account(alice.pubkey(), wallet(2_000_000_000)).unwrap();
    println!("blockhash {}", svm.latest_blockhash());
    let mut loaded = vec![];
    for file in files {
        let bytes = std::fs::read(file).unwrap();
        let version = bytes[48];
        let program = Address::new_from_array(hash(&format!("probe for sBPF v{version}")));
        match svm.add_program(program, &bytes) {
            Ok(_) => loaded.push((version, program)),
            Err(_) => println!("sBPF v{version}: this runtime does not accept the program"),
        }
    }
    let mut chain = Chain { svm, payer, alice };
    let payer = chain.payer.pubkey();
    let alice = chain.alice.pubkey();
    for (version, program) in loaded {
        let mut numbers = vec![4u8];
        for n in [0xFEDC_BA98_7654_3210u64, 0x0123_4567_89AB_CDEF, 1_000_003] {
            numbers.extend_from_slice(&n.to_le_bytes());
        }
        chain.run(&format!("sBPF v{version}, arithmetic"), &[Instruction { program_id: program, accounts: vec![], data: numbers }]);
        let sysvar = AccountMeta::new_readonly("Sysvar1nstructions1111111111111111111111111".parse::<Address>().unwrap(), false);
        chain.run(&format!("sBPF v{version}, reads its own transaction"), &[transfer(&payer, &alice, 1_000 + version as u64),
            Instruction { program_id: program, accounts: vec![sysvar], data: vec![2] }]);
    }
}

// ------------------------------------------------------- built-in programs

const CONFIG: Address = address!("Config1111111111111111111111111111111111111");
const LOOKUP_TABLE: Address = address!("AddressLookupTab1e1111111111111111111111111");
const STAKE: Address = address!("Stake11111111111111111111111111111111111111");
const RECENT_BLOCKHASHES: Address = address!("SysvarRecentB1ockHashes11111111111111111111");
const RENT: Address = address!("SysvarRent111111111111111111111111111111111");
const CLOCK: Address = address!("SysvarC1ock11111111111111111111111111111111");
const STAKE_HISTORY: Address = address!("SysvarStakeHistory1111111111111111111111111");

/// A system program instruction: a 32-bit tag, then the fields given.
fn system(tag: u32, fields: &[&[u8]], accounts: Vec<AccountMeta>) -> Instruction {
    Instruction { program_id: SYSTEM, accounts, data: [&tag.to_le_bytes()[..], &fields.concat()].concat() }
}
fn tagged(program_id: Address, tag: u32, fields: &[&[u8]], accounts: Vec<AccountMeta>) -> Instruction {
    Instruction { program_id, accounts, data: [&tag.to_le_bytes()[..], &fields.concat()].concat() }
}
fn text(s: &str) -> Vec<u8> {
    [&(s.len() as u64).to_le_bytes()[..], s.as_bytes()].concat()
}
fn with_seed(base: &Address, seed: &str, owner: &Address) -> Address {
    Address::new_from_array(Sha256::digest([base.as_ref(), seed.as_bytes(), owner.as_ref()].concat()).into())
}
fn w(key: Address) -> AccountMeta { AccountMeta::new(key, false) }
fn ws(key: Address) -> AccountMeta { AccountMeta::new(key, true) }
fn r(key: Address) -> AccountMeta { AccountMeta::new_readonly(key, false) }
fn rs(key: Address) -> AccountMeta { AccountMeta::new_readonly(key, true) }

impl Chain {
    /// One line describing an account: balance, size, owner and a hash of its data.
    fn show(&self, name: &str, key: &Address) {
        match self.svm.get_account(key) {
            Some(a) => println!("  {name}: {} lamports, {} bytes, owner {}, data {}", a.lamports, a.data.len(), a.owner,
                Address::new_from_array(Sha256::digest(&a.data).into())),
            None => println!("  {name}: no such account"),
        }
    }
    fn signed(&mut self, label: &str, extra: &[&Keypair], instructions: &[Instruction]) {
        let mut signers = vec![&self.payer];
        signers.extend_from_slice(extra);
        let tx = Transaction::new(&signers, Message::new(instructions, Some(&self.payer.pubkey())), self.svm.latest_blockhash());
        self.send(label, tx);
    }
}

const LOADER: Address = address!("BPFLoaderUpgradeab1e11111111111111111111111");

/// Uploads `code` into a new buffer account, 900 bytes per transaction.
fn upload(chain: &mut Chain, name: &str, code: &[u8]) -> Address {
    let buffer_keys = Keypair::new_from_array(hash(name));
    let buffer = buffer_keys.pubkey();
    let payer = chain.payer.pubkey();
    let size = 37 + code.len();
    let rent = (128 + size as u64) * 6960;
    chain.signed(&format!("create {name}"), &[&buffer_keys], &[create_account(&payer, &buffer, rent, size as u64, &LOADER),
        tagged(LOADER, 0, &[], vec![w(buffer), r(payer)])]);
    for (i, chunk) in code.chunks(900).enumerate() {
        chain.signed(&format!("write piece {i} into {name}"), &[], &[tagged(LOADER, 1,
            &[&((i * 900) as u32).to_le_bytes(), &(chunk.len() as u64).to_le_bytes(), chunk], vec![w(buffer), rs(payer)])]);
    }
    chain.show(name, &buffer);
    buffer
}

fn builtins(counter_so: &str, noop_so: &str) {
    let mut svm = LiteSVM::new();
    // the stake, config and lookup table programs are bytecode: run the builds in programs/, as the Lean test
    // does (the newer LiteSVM bundles newer builds of two and no config program), from slot 0 (it starts near
    // mainnet's slot, which a lookup table records)
    svm.warp_to_slot(0);
    for (program, name) in [(STAKE, "Stake11111111111111111111111111111111111111"),
            (CONFIG, "Config1111111111111111111111111111111111111"), (LOOKUP_TABLE, "AddressLookupTab1e1111111111111111111111111")] {
        svm.add_program(program, &std::fs::read(format!("programs/{name}.so")).unwrap()).unwrap();
    }
    let wallet = |lamports| Account { lamports, owner: SYSTEM, ..Default::default() };
    let payer_keys = Keypair::new_from_array(hash("payer"));
    let alice_keys = Keypair::new_from_array(hash("alice"));
    svm.set_account(payer_keys.pubkey(), wallet(10_000_000_000)).unwrap();
    svm.set_account(alice_keys.pubkey(), wallet(2_000_000_000)).unwrap();
    println!("blockhash {}", svm.latest_blockhash());
    let mut chain = Chain { svm, payer: payer_keys, alice: alice_keys };
    let payer = chain.payer.pubkey();
    let alice = chain.alice.pubkey();
    let alice_keys = Keypair::new_from_array(hash("alice"));

    // --- the system program: addresses derived from a base key and a seed
    let vault = with_seed(&payer, "vault", &SYSTEM);
    chain.signed("create an account at a seed-derived address", &[], &[system(3, &[payer.as_ref(), &text("vault"),
        &1_000_000_000u64.to_le_bytes(), &0u64.to_le_bytes(), SYSTEM.as_ref()], vec![ws(payer), w(vault)])]);
    chain.show("vault", &vault);
    chain.signed("transfer out of it, signed by the base", &[], &[system(11, &[&250_000_000u64.to_le_bytes(), &text("vault"),
        SYSTEM.as_ref()], vec![w(vault), rs(payer), w(alice)])]);
    chain.show("vault", &vault);
    chain.signed("transfer with the wrong seed", &[], &[system(11, &[&1u64.to_le_bytes(), &text("vaults"),
        SYSTEM.as_ref()], vec![w(vault), rs(payer), w(alice)])]);
    let ledger = with_seed(&payer, "ledger", &CONFIG);
    chain.signed("fund, allocate and assign a seed-derived address", &[], &[transfer(&payer, &ledger, 1_447_680),
        system(9, &[payer.as_ref(), &text("ledger"), &80u64.to_le_bytes(), CONFIG.as_ref()], vec![w(ledger), rs(payer)]),
        system(10, &[payer.as_ref(), &text("ledger"), CONFIG.as_ref()], vec![w(ledger), rs(payer)])]);
    chain.show("ledger", &ledger);
    chain.signed("a seed longer than 32 bytes", &[], &[system(9, &[payer.as_ref(), &text("a seed that is much longer than is allowed"),
        &80u64.to_le_bytes(), CONFIG.as_ref()], vec![w(ledger), rs(payer)])]);

    // --- the system program: nonce accounts
    let nonce_keys = Keypair::new_from_array(hash("nonce"));
    let nonce = nonce_keys.pubkey();
    chain.signed("create a nonce account", &[&nonce_keys], &[create_account(&payer, &nonce, 2_000_000, 80, &SYSTEM),
        system(6, &[payer.as_ref()], vec![w(nonce), r(RECENT_BLOCKHASHES), r(RENT)])]);
    chain.show("nonce", &nonce);
    chain.signed("initialize it again", &[], &[system(6, &[alice.as_ref()], vec![w(nonce), r(RECENT_BLOCKHASHES), r(RENT)])]);
    chain.signed("advance it before the blockhash changed", &[], &[system(4, &[], vec![w(nonce), r(RECENT_BLOCKHASHES), rs(payer)])]);
    chain.signed("give it to alice", &[], &[system(7, &[alice.as_ref()], vec![w(nonce), rs(payer)])]);
    chain.show("nonce", &nonce);
    chain.signed("the old authority tries to advance it", &[], &[transfer(&payer, &alice, 1),
        system(4, &[], vec![w(nonce), r(RECENT_BLOCKHASHES), rs(payer)])]);
    chain.signed("alice withdraws a little", &[&alice_keys], &[system(5, &[&100_000u64.to_le_bytes()],
        vec![w(nonce), w(alice), r(RECENT_BLOCKHASHES), r(RENT), rs(alice)])]);
    chain.signed("alice withdraws too much", &[&alice_keys], &[system(5, &[&500_000u64.to_le_bytes()],
        vec![w(nonce), w(alice), r(RECENT_BLOCKHASHES), r(RENT), rs(alice)])]);
    chain.svm.expire_blockhash();
    println!("blockhash {}", chain.svm.latest_blockhash());
    chain.signed("advance it after the blockhash changed", &[&alice_keys], &[system(4, &[], vec![w(nonce), r(RECENT_BLOCKHASHES), rs(alice)])]);
    chain.show("nonce", &nonce);
    chain.signed("advance it twice", &[&alice_keys], &[transfer(&payer, &alice, 2), system(4, &[], vec![w(nonce), r(RECENT_BLOCKHASHES), rs(alice)])]);
    chain.signed("close it while its nonce is current", &[&alice_keys], &[system(5, &[&1_900_000u64.to_le_bytes()],
        vec![w(nonce), w(alice), r(RECENT_BLOCKHASHES), r(RENT), rs(alice)])]);
    chain.show("nonce", &nonce);

    // --- the config program (bytecode): a record with a list of keys that must sign changes to it
    let record_keys = Keypair::new_from_array(hash("record"));
    let record = record_keys.pubkey();
    let mut store = vec![1u8];
    store.extend_from_slice(alice.as_ref());
    store.push(1);
    store.extend_from_slice(b"what the record says");
    chain.signed("create a config record", &[&record_keys, &alice_keys], &[create_account(&payer, &record, 1_670_400, 112, &CONFIG),
        Instruction { program_id: CONFIG, accounts: vec![ws(record), rs(alice)], data: store.clone() }]);
    chain.show("record", &record);
    store[40] = b'W';
    chain.signed("change it without the key it names", &[&record_keys], &[Instruction { program_id: CONFIG, accounts: vec![ws(record)], data: store.clone() }]);
    chain.signed("change it with that key", &[&alice_keys], &[Instruction { program_id: CONFIG, accounts: vec![w(record), rs(alice)], data: store }]);
    chain.show("record", &record);

    // --- address lookup tables (bytecode): create one, add addresses, then use it in a version 0 transaction
    let (table, bump) = Address::find_program_address(&[payer.as_ref(), &0u64.to_le_bytes()], &LOOKUP_TABLE);
    let carol = Address::new_from_array(hash("carol"));
    let dave = Address::new_from_array(hash("dave"));
    chain.signed("create a lookup table", &[], &[tagged(LOOKUP_TABLE, 0, &[&0u64.to_le_bytes(), &[bump]],
        vec![w(table), r(payer), ws(payer), r(SYSTEM)])]);
    chain.show("table", &table);
    chain.signed("add two addresses to it", &[], &[tagged(LOOKUP_TABLE, 2, &[&2u64.to_le_bytes(), carol.as_ref(), dave.as_ref()],
        vec![w(table), rs(payer), ws(payer), r(SYSTEM)])]);
    chain.show("table", &table);
    let lookup = AddressLookupTableAccount { key: table, addresses: vec![carol, dave] };
    let via_table = |chain: &Chain, to: &Address, lamports: u64| {
        let message = v0::Message::try_compile(&payer, &[transfer(&payer, to, lamports)], &[lookup.clone()], chain.svm.latest_blockhash()).unwrap();
        VersionedTransaction::try_new(VersionedMessage::V0(message), &[&chain.payer]).unwrap()
    };
    let tx = via_table(&chain, &dave, 1_000_000_000);
    chain.send("pay an address through the table in the slot it was added", tx);
    chain.svm.warp_to_slot(1);
    let tx = via_table(&chain, &dave, 1_000_000_001);
    chain.send("pay it through the table one slot later", tx);
    chain.show("dave", &dave);
    chain.signed("freeze the table", &[], &[tagged(LOOKUP_TABLE, 1, &[], vec![w(table), rs(payer)])]);
    chain.signed("add to the frozen table", &[], &[tagged(LOOKUP_TABLE, 2, &[&1u64.to_le_bytes(), alice.as_ref()],
        vec![w(table), rs(payer), ws(payer), r(SYSTEM)])]);
    chain.show("table", &table);

    // --- the stake program (bytecode): a stake account is created, handed over, split and drawn down
    let stake_keys = Keypair::new_from_array(hash("stake"));
    let stake = stake_keys.pubkey();
    let half_keys = Keypair::new_from_array(hash("half"));
    let half = half_keys.pubkey();
    chain.signed("create a stake account", &[&stake_keys], &[create_account(&payer, &stake, 3_000_000_000, 200, &STAKE),
        tagged(STAKE, 0, &[payer.as_ref(), payer.as_ref(), &[0u8; 48]], vec![w(stake), r(RENT)])]);
    chain.show("stake", &stake);
    chain.signed("initialize it again", &[], &[tagged(STAKE, 0, &[alice.as_ref(), alice.as_ref(), &[0u8; 48]], vec![w(stake), r(RENT)])]);
    chain.signed("make alice the withdrawer", &[], &[tagged(STAKE, 1, &[alice.as_ref(), &1u32.to_le_bytes()], vec![w(stake), r(CLOCK), rs(payer)])]);
    chain.show("stake", &stake);
    chain.signed("split off a third", &[&half_keys], &[create_account(&payer, &half, 2_282_880, 200, &STAKE),
        tagged(STAKE, 3, &[&1_000_000_000u64.to_le_bytes()], vec![w(stake), w(half), rs(payer)])]);
    chain.show("stake", &stake);
    chain.show("the split", &half);
    chain.signed("the old withdrawer tries to withdraw", &[], &[tagged(STAKE, 4, &[&500_000_000u64.to_le_bytes()],
        vec![w(stake), w(alice), r(CLOCK), r(STAKE_HISTORY), rs(payer)])]);
    chain.signed("alice withdraws", &[&alice_keys], &[tagged(STAKE, 4, &[&500_000_000u64.to_le_bytes()],
        vec![w(stake), w(alice), r(CLOCK), r(STAKE_HISTORY), rs(alice)])]);
    chain.show("stake", &stake);
    chain.signed("alice withdraws below the reserve", &[&alice_keys], &[tagged(STAKE, 4, &[&1_499_000_000u64.to_le_bytes()],
        vec![w(stake), w(alice), r(CLOCK), r(STAKE_HISTORY), rs(alice)])]);

    // --- the loader: a program is uploaded into a buffer, deployed, called, upgraded, handed over, extended, closed
    let counter_code = std::fs::read(counter_so).unwrap();
    let buffer = upload(&mut chain, "a buffer", &counter_code);
    chain.signed("someone else writes into the buffer", &[&alice_keys], &[tagged(LOADER, 1,
        &[&0u32.to_le_bytes(), &4u64.to_le_bytes(), b"oops"], vec![w(buffer), rs(alice)])]);
    let program_keys = Keypair::new_from_array(hash("deployed program"));
    let program = program_keys.pubkey();
    let (program_data, _) = Address::find_program_address(&[program.as_ref()], &LOADER);
    let room = 2 * counter_code.len() as u64;
    chain.signed("deploy the program", &[&program_keys], &[create_account(&payer, &program, 1_141_440, 36, &LOADER),
        tagged(LOADER, 2, &[&room.to_le_bytes()], vec![ws(payer), w(program_data), w(program), w(buffer), r(RENT), r(CLOCK), r(SYSTEM), rs(payer)])]);
    chain.show("program", &program);
    chain.show("program data", &program_data);
    chain.show("a buffer", &buffer);
    chain.svm.warp_to_slot(2);
    let tally_keys = Keypair::new_from_array(hash("tally"));
    let tally = tally_keys.pubkey();
    let call = |data: Vec<u8>| Instruction { program_id: program, accounts: vec![w(tally)], data };
    chain.signed("call the deployed program", &[&tally_keys], &[create_account(&payer, &tally, 946_560, 8, &program),
        call(vec![0]), call(vec![1]), call(vec![1]), call(vec![1])]);
    chain.show("tally", &tally);
    let noop_code = std::fs::read(noop_so).unwrap();
    let second = upload(&mut chain, "a second buffer", &noop_code);
    let upgrade = |authority: Address, buffer: Address| tagged(LOADER, 3, &[], vec![w(program_data), w(program), w(buffer), w(payer), r(RENT), r(CLOCK), rs(authority)]);
    chain.signed("someone else upgrades the program", &[&alice_keys], &[upgrade(alice, second)]);
    chain.signed("upgrade the program", &[], &[upgrade(payer, second)]);
    chain.show("program data", &program_data);
    chain.svm.warp_to_slot(3);
    chain.signed("call the upgraded program", &[], &[transfer(&payer, &alice, 3), call(vec![1])]);
    chain.show("tally", &tally);
    chain.signed("hand the program to alice", &[], &[tagged(LOADER, 4, &[], vec![w(program_data), rs(payer), r(alice)])]);
    chain.signed("close the second buffer", &[], &[tagged(LOADER, 5, &[], vec![w(second), w(alice), rs(payer)])]);
    chain.show("a second buffer", &second);
    chain.signed("alice makes the program immutable", &[&alice_keys], &[transfer(&payer, &alice, 4), tagged(LOADER, 4, &[], vec![w(program_data), rs(alice)])]);
    chain.signed("an instruction for the old loader", &[], &[Instruction { program_id: address!("BPFLoader2111111111111111111111111111111111"), accounts: vec![], data: vec![0, 0, 0, 0] }]);
}

// ------------------------------------------------------------ the verifier

/// Programs the loader must refuse to deploy, and some it must accept: the four files given (counter.so for
/// sBPF v0, then the sysvar probe for v1, v2 and v3) with a few instructions replaced. Each change is (file,
/// what it is, and the instructions put in, as slot and eight bytes). The same table is in tests/verifier.lean.
const VERIFIER_CASES: &[(usize, &str, &[(usize, &str)])] = &[
    (0, "an opcode that is no instruction", &[(0, "0600000000000000")]),
    (0, "a 32-bit jump, which v0 does not have", &[(0, "1600000000000000")]),
    (0, "a v2 load in v0", &[(0, "8c00000000000000")]),
    (0, "an upper half, which v0 does not have", &[(0, "f700000000000000")]),
    (0, "a jump past the end", &[(0, "0500c80000000000")]),
    (0, "a jump before the start", &[(0, "0500feff00000000")]),
    (0, "a jump into the second slot of a constant", &[(60, "0500010000000000")]),
    (0, "a constant without its second slot", &[(0, "1800000000000000")]),
    (0, "a constant in the last slot", &[(114, "1800000000000000")]),
    (0, "a division by the constant 0", &[(0, "3700000000000000")]),
    (0, "a 32-bit remainder by the constant 0", &[(0, "9400000000000000")]),
    (0, "a shift by 64", &[(0, "6700000040000000")]),
    (0, "a 32-bit shift by 32", &[(0, "7400000020000000")]),
    (0, "a shift by a negative constant", &[(0, "c7000000ffffffff")]),
    (0, "a byte swap 8 bits wide", &[(0, "dc00000008000000")]),
    (0, "a move into r10", &[(0, "bf0a000000000000")]),
    (0, "r10 moved down by 64, in v0", &[(0, "070a0000c0ffffff")]),
    (0, "register 11 written", &[(0, "b70b000000000000")]),
    (0, "register 11 read", &[(0, "bfb0000000000000")]),
    (0, "a call through register 10", &[(0, "8d0000000a000000")]),
    (0, "a call through a negative register", &[(0, "8d000000ffffffff")]),
    (0, "allowed: a store through r10, a call through r9, a shift by 63, a swap, a negation, jumps to itself and to the end",
        &[(0, "7b1af8ff00000000"), (1, "8d00000009000000"), (2, "670000003f000000"), (3, "d400000010000000"),
          (4, "8700000000000000"), (5, "0500ffff00000000"), (6, "05006b0000000000")]),
    (1, "allowed in v1: r10 moved down by 64", &[(3, "070a0000c0ffffff")]),
    (1, "v1: r10 moved by 8", &[(3, "070a0000f8ffffff")]),
    (1, "v1: r10 moved by a subtraction", &[(3, "170a000040000000")]),
    (2, "v2: a constant in two slots", &[(3, "1800000000000000"), (4, "0000000000000000")]),
    (2, "v2: a load as v0 writes it", &[(3, "6100000000000000")]),
    (2, "v2: a 32-bit product with a constant", &[(3, "2400000003000000")]),
    (2, "v2: an unsigned quotient by the constant 0", &[(3, "5600000000000000")]),
    (2, "v2: a little-endian swap", &[(3, "d400000010000000")]),
    (2, "v2: a call through register 10", &[(3, "8da0000000000000")]),
    (2, "allowed in v2: a store, a load, a call through r9, an upper half, a store through r10",
        &[(3, "8700000000000000"), (4, "8c00000000000000"), (5, "8d90000000000000"), (6, "f700000001000000"),
          (7, "9f1af8ff00000000")]),
    (3, "v3: a call through register 10", &[(6, "8d0a000000000000")]),
    (3, "v3: r10 moved down by 64", &[(6, "070a0000c0ffffff")]),
    (3, "v3: a product as v2 writes it", &[(6, "8600000003000000")]),
    (3, "v3: a 32-bit jump past the end", &[(6, "1600ff7f00000000")]),
    (3, "allowed in v3: a 32-bit jump, a call through r9", &[(6, "1600000000000000"), (7, "8d09000000000000")]),
];

/// Where each file's instructions begin.
const VERIFIER_TEXT: [usize; 4] = [120, 288, 288, 3144];

/// Files the loader must refuse, and one it must accept, for what is in their headers and tables: the same
/// four files with bytes replaced, given as file offset and hex. The same table is in tests/verifier.lean.
const FILE_CASES: &[(usize, &str, &[(usize, &str)])] = &[
    (0, "a big-endian file", &[(5, "02")]),
    (0, "a file of ELF version 0", &[(6, "00")]),
    (0, "an operating system ABI", &[(7, "03")]),
    (0, "an executable, not a shared object", &[(16, "0200")]),
    (0, "a header of version 0", &[(20, "00000000")]),
    (0, "a header 63 bytes long", &[(52, "3f00")]),
    (0, "program headers 55 bytes long", &[(54, "3700")]),
    (0, "section headers 65 bytes long", &[(58, "4100")]),
    (0, "no section name table", &[(62, "0000")]),
    (0, "program headers inside the file header", &[(32, "0800000000000000")]),
    (0, "a segment past the end of the file", &[(96, "0010000000000000")]),
    (0, "a first section that is not the null section", &[(1068, "01000000")]),
    (0, "a section name with no end", &[(1192, "11000000")]),
    (0, "two .text sections", &[(1192, "01000000")]),
    (0, "a section past the end of the file", &[(1224, "0010000000000000")]),
    (0, "a .bss section", &[(1047, "2e62737300")]),
    (0, "allowed: machine 263", &[(18, "0701")]),
    (1, "v1: relocation entries 8 bytes long", &[(67136, "0800000000000000")]),
    (1, "v1: an empty relocation table", &[(67120, "0000000000000000")]),
    (1, "v1: dynamic symbols at no section's address", &[(67168, "0100000000000000")]),
    (1, "v1: a writable .data section", &[(74356, "00")]),
    (3, "v3: machine 263", &[(18, "0701")]),
    (3, "v3: an ABI version", &[(8, "01")]),
    (3, "v3: padding that is not zero", &[(12, "01")]),
    (3, "v3: an operating system ABI", &[(7, "03")]),
    (3, "v3: a header of version 0", &[(20, "00000000")]),
    (3, "v3: a header 63 bytes long", &[(52, "3f00")]),
    (3, "v3: a big-endian file", &[(5, "02")]),
    (3, "v3: a file of ELF version 0", &[(6, "00")]),
    (1, "v1: a relocation of type 2", &[(68008, "02")]),
    (1, "v1: a relocation of type 0", &[(68008, "00")]),
    (1, "allowed v1: a relocation of type 1", &[(68008, "01")]),
    (1, "v1: a call naming symbol 18 of 18", &[(73404, "12000000")]),
    (1, "v1: a call to a system call no one provides", &[(67719, "78")]),
    (1, "v1: a call to sol_alloc_free_", &[(67869, "736f6c5f616c6c6f635f667265655f00")]),
    (1, "v1: a call to sol_get_fees_sysvar", &[(67869, "736f6c5f6765745f666565735f737973766172")]),
    (1, "v1: a function outside .text", &[(67288, "1000000000000000")]),
    (1, "v1: a function at address 0", &[(67288, "0000000000000000")]),
    (1, "v1: a function symbol of no type", &[(67284, "10")]),
    (1, "allowed v1: a function named entrypoint", &[(67280, "0e000000")]),
    (1, "v1: a function's name past its table", &[(67280, "36010000")]),
    (1, "allowed v1: a function with an empty name", &[(67280, "35010000")]),
    (1, "allowed v1: a call to the entry point by symbol", &[(73404, "02000000")]),
    (1, "v1: two functions named entrypoint", &[(73404, "02000000"), (67280, "0e000000")]),
    (1, "v1: a constant's address of 0", &[(556, "00000000"), (564, "00000000")]),
    (1, "v1: a relocation outside the file", &[(68000, "00ffffff00000000")]),
    (1, "allowed v1: a relocation in the file's last 8 bytes", &[(68000, "e024010000000000")]),
    (1, "v1: a relocation in the file's last 4 bytes", &[(68000, "e424010000000000")]),
    (1, "v1: a call past the code", &[(300, "ffffff7f")]),
    (1, "v1: a call before the code", &[(300, "fdffffff")]),
    (1, "allowed v1: a call to the last instruction", &[(300, "6d1e0000")]),
    (1, "v1: a call to just past the code", &[(300, "6e1e0000")]),
    (2, "v2: a call to a system call no one provides", &[(65127, "78")]),
    (0, "a .text at an address other than its offset", &[(1144, "8000000000000000"), (24, "8000000000000000")]),
];

/// Programs put in place as if deployed long ago, for `verifier`: loaded as the runtime loads them, then run.
const RUN_CASES: &[(usize, &str, &[(usize, &str)])] = &[
    (0, "a read of the read-only region's first byte", &[(120, "1801000000000000000000000100000071100000000000009500000000000000")]),
    (0, "a read of the first byte of .text", &[(120, "1801000078000000000000000100000071100000000000009500000000000000")]),
    (0, "a read of the last byte of .text", &[(120, "180100000f040000000000000100000071100000000000009500000000000000")]),
    (0, "a read past the read-only sections", &[(120, "1801000010040000000000000100000071100000000000009500000000000000")]),
    (0, ".text at address 0x80, read there", &[(1144, "8000000000000000"), (24, "8000000000000000"), (120, "1801000080000000000000000100000071100000000000009500000000000000")]),
    (0, ".text at address 0x80, read below it", &[(1144, "8000000000000000"), (24, "8000000000000000"), (120, "1801000078000000000000000100000071100000000000009500000000000000")]),
    (0, ".text at an address past 4 GiB", &[(1144, "0800000001000000"), (24, "0800000001000000"), (120, "1801000000000000000000000100000071100000000000009500000000000000")]),
    (0, ".text ending at the length of the file", &[(1144, "5001000000000000"), (24, "5001000000000000"), (120, "1801000000000000000000000100000071100000000000009500000000000000")]),
    (0, ".text ending past the length of the file", &[(1144, "5801000000000000"), (24, "5801000000000000"), (120, "1801000000000000000000000100000071100000000000009500000000000000")]),
    (1, "v1: .rodata placed over .text", &[(74552, "2001000000000000")]),
];

/// For `verifier`: a chain like `LiteSVM::new()`'s, with mainnet's features and the one that allows only sBPF v3
/// programs to be deployed. (agave-feature-set is a dependency of oracle-next only; the older oracle uses
/// mainnet's features alone, and its output for that part is not a reference.)
#[cfg(feature = "vote")]
fn only_v3_chain() -> LiteSVM {
    let mut features = LiteSVM::mainnet_feature_set();
    features.activate(&agave_feature_set::disable_sbpf_v0_v1_v2_deployment::id(), 0);
    LiteSVM::default().with_feature_set(features).with_builtins().with_lamports(1_000_000_000_000_000)
        .with_sysvars().with_feature_accounts().with_default_programs().with_sigverify(true).with_blockhash_check(true)
}

#[cfg(not(feature = "vote"))]
fn only_v3_chain() -> LiteSVM {
    LiteSVM::new()
}

fn verifier(files: &[String]) {
    let mut svm = LiteSVM::new();
    let wallet = |lamports| Account { lamports, owner: SYSTEM, ..Default::default() };
    let payer_keys = Keypair::new_from_array(hash("payer"));
    let alice_keys = Keypair::new_from_array(hash("alice"));
    // (the newer LiteSVM starts at a slot near mainnet's, which a deployed program's data records)
    svm.warp_to_slot(0);
    svm.set_account(payer_keys.pubkey(), wallet(1_000_000_000_000)).unwrap();
    svm.set_account(alice_keys.pubkey(), wallet(2_000_000_000)).unwrap();
    println!("blockhash {}", svm.latest_blockhash());
    let mut chain = Chain { svm, payer: payer_keys, alice: alice_keys };
    let payer = chain.payer.pubkey();
    let codes: Vec<Vec<u8>> = files.iter().map(|f| std::fs::read(f).unwrap()).collect();
    // a buffer holding `code`, written in place (the upload itself is tested in `builtins`)
    let buffer_with = |chain: &mut Chain, name: &str, code: &[u8]| {
        let buffer = Address::new_from_array(hash(name));
        let data = [&1u32.to_le_bytes()[..], &[1], payer.as_ref(), code].concat();
        let lamports = (128 + data.len() as u64) * 6960;
        chain.svm.set_account(buffer, Account { lamports, data, owner: LOADER, ..Default::default() }).unwrap();
        buffer
    };
    let deploy = |chain: &mut Chain, label: &str, name: &str, code: &[u8]| {
        let buffer = buffer_with(chain, &format!("buffer for {name}"), code);
        let program_keys = Keypair::new_from_array(hash(name));
        let program = program_keys.pubkey();
        let (program_data, _) = Address::find_program_address(&[program.as_ref()], &LOADER);
        chain.signed(label, &[&program_keys], &[create_account(&payer, &program, 1_141_440, 36, &LOADER),
            tagged(LOADER, 2, &[&(code.len() as u64).to_le_bytes()], vec![ws(payer), w(program_data), w(program), w(buffer),
                r(RENT), r(CLOCK), r(SYSTEM), rs(payer)])]);
        (program, program_data)
    };
    for (n, (file, what, changes)) in VERIFIER_CASES.iter().enumerate() {
        let mut code = codes[*file].clone();
        for (slot, word) in changes.iter() {
            for k in 0..8 {
                code[VERIFIER_TEXT[*file] + 8 * slot + k] = u8::from_str_radix(&word[2 * k..2 * k + 2], 16).unwrap();
            }
        }
        deploy(&mut chain, &format!("deploy {what}"), &format!("program {n}"), &code);
    }
    // an upgrade is checked the same way
    let (program, program_data) = deploy(&mut chain, "deploy counter.so as it is", "the upgraded program", &codes[0]);
    chain.svm.warp_to_slot(2);
    let mut bad = codes[0].clone();
    bad[VERIFIER_TEXT[0]..VERIFIER_TEXT[0] + 8].copy_from_slice(&[6, 0, 0, 0, 0, 0, 0, 0]);
    let buffer = buffer_with(&mut chain, "a bad upgrade", &bad);
    chain.signed("upgrade it to an opcode that is no instruction", &[], &[tagged(LOADER, 3, &[],
        vec![w(program_data), w(program), w(buffer), w(payer), r(RENT), r(CLOCK), rs(payer)])]);
    chain.show("program data", &program_data);
    for (n, (file, what, changes)) in FILE_CASES.iter().enumerate() {
        let mut code = codes[*file].clone();
        for (at, bytes) in changes.iter() {
            for k in 0..bytes.len() / 2 {
                code[at + k] = u8::from_str_radix(&bytes[2 * k..2 * k + 2], 16).unwrap();
            }
        }
        deploy(&mut chain, &format!("deploy {what}"), &format!("file program {n}"), &code);
    }
    // programs put in place as if deployed long ago: loaded as the runtime loads them (not as a deployment
    // is checked), then run
    for (n, (file, what, changes)) in RUN_CASES.iter().enumerate() {
        let mut code = codes[*file].clone();
        for (at, bytes) in changes.iter() {
            for k in 0..bytes.len() / 2 {
                code[at + k] = u8::from_str_radix(&bytes[2 * k..2 * k + 2], 16).unwrap();
            }
        }
        let program = Address::new_from_array(hash(&format!("run program {n}")));
        let (program_data, _) = Address::find_program_address(&[program.as_ref()], &LOADER);
        let data = [&3u32.to_le_bytes()[..], &0u64.to_le_bytes(), &[0u8; 33], &code].concat();
        chain.svm.set_account(program_data, Account { lamports: 1_000_000_000, data, owner: LOADER, ..Default::default() }).unwrap();
        let data = [&2u32.to_le_bytes()[..], program_data.as_ref()].concat();
        let account = Account { lamports: 1_141_440, data, owner: LOADER, executable: true, ..Default::default() };
        match chain.svm.set_account(program, account) {
            Ok(()) => {
                println!("load {what}: loaded");
                chain.signed(&format!("run {what}"), &[], &[Instruction { program_id: program, accounts: vec![], data: vec![] }]);
            }
            Err(_) => println!("load {what}: refused"),
        }
    }
    // more room for a program: at least 10 KiB at a time, by ExtendProgram only (its checked form, tag 9,
    // was never switched on, and Agave 4 no longer knows it), and not once the program is immutable
    for (what, tag, bytes) in [("extend the program with the checked form", 9, 10_240u32), ("extend the program by 1 KiB", 6, 1_024),
            ("extend the program by 10 KiB", 6, 10_240)] {
        let accounts = if tag == 9 { vec![w(program_data), w(program), rs(payer), r(SYSTEM), ws(payer)] }
            else { vec![w(program_data), w(program), r(SYSTEM), ws(payer)] };
        chain.signed(what, &[], &[tagged(LOADER, tag, &[&bytes.to_le_bytes()], accounts)]);
    }
    chain.signed("make the program immutable", &[], &[tagged(LOADER, 4, &[], vec![w(program_data), rs(payer)])]);
    chain.signed("extend the immutable program", &[], &[tagged(LOADER, 6, &[&10_248u32.to_le_bytes()],
        vec![w(program_data), w(program), r(SYSTEM), ws(payer)])]);
    chain.show("program data", &program_data);
    // a chain like mainnet's but with the feature that allows only sBPF v3 programs to be deployed: no other
    // version may be deployed or upgraded to, nor an older program made immutable; extending one still works
    let mut svm = only_v3_chain();
    svm.warp_to_slot(0);
    svm.set_account(Keypair::new_from_array(hash("payer")).pubkey(), wallet(1_000_000_000_000)).unwrap();
    svm.set_account(Keypair::new_from_array(hash("alice")).pubkey(), wallet(2_000_000_000)).unwrap();
    let mut chain = Chain { svm, payer: Keypair::new_from_array(hash("payer")), alice: Keypair::new_from_array(hash("alice")) };
    let alice = chain.alice.pubkey();
    for (n, code) in codes.iter().enumerate() {
        deploy(&mut chain, &format!("only v3: deploy {}", ["counter.so", "the v1 probe", "the v2 probe", "the v3 probe"][n]),
            &format!("v3-only program {n}"), code);
    }
    // programs deployed before, with the payer as their authority
    let place = |chain: &mut Chain, name: &str, code: &[u8], room: usize| {
        let program = Address::new_from_array(hash(name));
        let (program_data, _) = Address::find_program_address(&[program.as_ref()], &LOADER);
        let mut data = [&3u32.to_le_bytes()[..], &0u64.to_le_bytes(), &[1], payer.as_ref(), code].concat();
        data.resize(45 + room, 0);
        chain.svm.set_account(program_data, Account { lamports: 1_000_000_000, data, owner: LOADER, ..Default::default() }).unwrap();
        let data = [&2u32.to_le_bytes()[..], program_data.as_ref()].concat();
        // (the older oracle cannot load the v3 program)
        let _ = chain.svm.set_account(program, Account { lamports: 1_141_440, data, owner: LOADER, executable: true, ..Default::default() });
        (program, program_data)
    };
    let (old0, old0_data) = place(&mut chain, "an old v0 program", &codes[0], codes[3].len());
    let (_, old1_data) = place(&mut chain, "an old v1 program", &codes[1], codes[1].len());
    let (old2, old2_data) = place(&mut chain, "an old v2 program", &codes[2], codes[2].len());
    let (_, old3_data) = place(&mut chain, "an old v3 program", &codes[3], codes[3].len());
    chain.svm.warp_to_slot(2);
    for (n, (what, code)) in [("upgrade the old v0 program to v0", &codes[0]), ("upgrade the old v0 program to v3", &codes[3])].iter().enumerate() {
        let buffer = buffer_with(&mut chain, &format!("v3-only upgrade {n}"), code);
        chain.signed(what, &[], &[tagged(LOADER, 3, &[], vec![w(old0_data), w(old0), w(buffer), w(payer), r(RENT), r(CLOCK), rs(payer)])]);
    }
    chain.signed("make the old v1 program immutable", &[], &[tagged(LOADER, 4, &[], vec![w(old1_data), rs(payer)])]);
    chain.signed("hand the old v1 program to alice", &[], &[tagged(LOADER, 4, &[], vec![w(old1_data), rs(payer), r(alice)])]);
    chain.signed("make the old v3 program immutable", &[], &[tagged(LOADER, 4, &[], vec![w(old3_data), rs(payer)])]);
    chain.signed("extend the old v2 program", &[], &[tagged(LOADER, 6, &[&10_240u32.to_le_bytes()],
        vec![w(old2_data), w(old2), r(SYSTEM), ws(payer)])]);
    for (name, account) in [("old v0 program data", old0_data), ("old v1 program data", old1_data), ("old v3 program data", old3_data)] {
        chain.show(name, &account);
    }
}

/// The report of tests/bls.lean, from blstrs: points, signatures, and when a certificate proves a block final.
#[cfg(feature = "bls")]
mod bls {
    use {
        blstrs::{pairing, G1Affine, G1Projective, G2Affine, G2Projective, Scalar},
        group::{prime::PrimeCurveAffine, Curve, Group},
    };

    const DOMAIN: &[u8] = b"BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_";
    const STRAY: &str = "81f9dfd3ee5e608fb85f55642c3d3bed4a69b88bd8296f97c4f48490502da3719c936021975dd7199150f08428f250040cf2ef94da514517fe35d5f02fca8414a72d7007b0718e145f4a4805b35323086d2b5a06ab56eb1d89567961edbd7091";

    fn hex(bytes: &[u8]) -> String {
        bytes.iter().map(|b| format!("{b:02x}")).collect()
    }

    fn point(message: &[u8]) -> G2Projective {
        G2Projective::hash_to_curve(message, DOMAIN, &[])
    }

    fn holds(key: &G1Projective, message: &[u8], signature: &G2Projective) -> bool {
        !bool::from(key.is_identity())
            && pairing(&key.to_affine(), &point(message).to_affine()) == pairing(&G1Affine::generator(), &signature.to_affine())
    }

    fn verdict(ok: bool) -> &'static str {
        if ok { "holds" } else { "does not hold" }
    }

    fn vote(kind: u8, slot: u64, block: &[u8], version: u16) -> Vec<u8> {
        [&[kind][..], &slot.to_le_bytes(), block, &version.to_le_bytes()].concat()
    }

    struct Validators {
        secrets: Vec<Scalar>,
        keys: Vec<G1Projective>,
        stakes: Vec<u64>,
    }

    impl Validators {
        /// The signatures of `message` by the validators of these ranks, added up and compressed.
        fn signed_by(&self, ranks: &[usize], message: &[u8]) -> [u8; 96] {
            ranks.iter().map(|&r| point(message) * self.secrets[r]).sum::<G2Projective>().to_affine().to_compressed()
        }

        /// The stake of the validators named, if `signature` is their signatures of `message` added up; otherwise 0.
        fn signed_stake(&self, ranks: &[usize], signature: &[u8; 96], message: &[u8]) -> u64 {
            if ranks.iter().any(|&r| r >= self.keys.len()) {
                return 0;
            }
            let key: G1Projective = ranks.iter().map(|&r| self.keys[r]).sum();
            match Option::<G2Affine>::from(G2Affine::from_compressed(signature)) {
                Some(s) if holds(&key, message, &s.into()) => ranks.iter().map(|&r| self.stakes[r]).sum(),
                _ => 0,
            }
        }

        /// Is the block final, with these ranks having voted for it and these that its slot is final (none: only the first vote)?
        fn claim(&self, for_it: &[usize], is_final: &[usize], block: &[u8], signed: (u64, u16), read: (u64, u16), known: bool) -> bool {
            let total: u64 = if known { self.stakes.iter().sum() } else { 0 };
            let for_block = self.signed_stake(for_it, &self.signed_by(for_it, &vote(1, signed.0, block, signed.1)), &vote(1, read.0, block, read.1));
            let for_slot = self.signed_stake(is_final, &self.signed_by(is_final, &vote(2, signed.0, &[], signed.1)), &vote(2, read.0, &[], read.1));
            if total == 0 {
                false
            } else if is_final.is_empty() {
                5 * for_block >= 4 * total
            } else {
                5 * for_slot >= 3 * total && 5 * for_block >= 3 * total
            }
        }
    }

    fn reading(bytes: &[u8; 96]) -> &'static str {
        if bool::from(G2Affine::from_compressed(bytes).is_some()) { "accepted" } else { "rejected" }
    }

    pub fn report() {
        let g = G1Projective::generator();
        println!("generator        {}", hex(&g.to_affine().to_compressed()));
        println!("twice it         {}", hex(&(g + g).to_affine().to_compressed()));
        println!("minus it         {}", hex(&(-g).to_affine().to_compressed()));
        let none = G2Projective::identity().to_affine().to_compressed();
        println!("no point         {}", hex(&none));
        for text in ["", "abc", "a vote"] {
            println!("point of \"{text}\": {}", hex(&point(text.as_bytes()).to_affine().to_compressed()));
        }
        let secrets: Vec<Scalar> = [
            [1, 0, 0, 0],
            [0x1234567890abcdef, 0x0fedcba098765432, 7, 0],
            [0x0102030405060708, 0x1112131415161718, 0x2122232425262728, 0x3132333435363738],
            [42, 42, 42, 42],
        ]
        .iter()
        .map(|words| Scalar::from_u64s_le(words).unwrap())
        .collect();
        let v = Validators { keys: secrets.iter().map(|s| g * s).collect(), secrets, stakes: vec![40, 30, 20, 10] };
        let block: Vec<u8> = (0..32u32).map(|i| (7 * i + 1) as u8).collect();
        let (slot, version) = (474737400u64, 50093u16);
        let for_block = vote(1, slot, &block, version);
        let for_slot = vote(2, slot, &[], version);
        println!("a vote for a block:     {}", hex(&for_block));
        println!("a vote a slot is final: {}", hex(&for_slot));
        for k in 0..4 {
            let signature = point(&for_block) * v.secrets[k];
            let bytes = signature.to_affine().to_compressed();
            println!("validator {k}: key {}", hex(&v.keys[k].to_affine().to_compressed()));
            println!("  signs the block {}", hex(&bytes));
            if k == 1 {
                println!(
                    "  which {}; for the other vote it {}; read back: {}",
                    verdict(holds(&v.keys[k], &for_block, &signature)),
                    verdict(holds(&v.keys[k], &for_slot, &signature)),
                    G2Affine::from_compressed(&bytes).unwrap() == signature.to_affine()
                );
            }
        }
        let all_keys: G1Projective = v.keys.iter().sum();
        println!("all keys added   {}, stake {}", hex(&all_keys.to_affine().to_compressed()), v.stakes.iter().sum::<u64>());
        let all = [0, 1, 2, 3];
        let stake = |named: &[usize], signed: &[usize]| v.signed_stake(named, &v.signed_by(signed, &for_block), &for_block);
        println!("all four sign:   {}", hex(&v.signed_by(&all, &for_block)));
        println!("stake behind it: {}; behind 0, 1 and 3: {}", stake(&all, &all), stake(&[0, 1, 3], &[0, 1, 3]));
        println!(
            "a bitmap naming one who did not sign: {}; the other vote: {}",
            stake(&all, &[0, 1, 2]),
            v.signed_stake(&all, &v.signed_by(&all, &for_block), &for_slot)
        );
        println!("a rank that does not exist: {}; nobody: {}", stake(&[0, 1, 2, 5], &[0, 1, 2]), v.signed_stake(&[], &none, &for_block));
        let claim = |for_it: &[usize], is_final: &[usize]| v.claim(for_it, is_final, &block, (slot, version), (slot, version), true);
        println!("80 of 100 vote for the block: final {}; 70: {}", claim(&[0, 1, 3], &[]), claim(&[0, 1], &[]));
        println!("60 for the block and 60 that the slot is final: {}; 60 and 50: {}", claim(&[0, 2], &[1, 2, 3]), claim(&[0, 2], &[0, 3]));
        println!(
            "another shred version: {}; no validators known: {}",
            v.claim(&all, &[], &block, (slot, version), (slot, version + 1), true),
            v.claim(&all, &[], &block, (slot, version), (slot, version), false)
        );
        let stray: Vec<u8> = (0..96).map(|i| u8::from_str_radix(&STRAY[2 * i..2 * i + 2], 16).unwrap()).collect();
        let stray: [u8; 96] = stray.try_into().unwrap();
        println!("a point outside the group: {}", hex(&stray));
        let mut changed = v.signed_by(&all, &for_block);
        changed[95] = 0;
        println!(
            "read as a signature: {} (it is on the curve: {}); a byte of a good one changed: {}",
            reading(&stray),
            bool::from(G2Affine::from_compressed_unchecked(&stray).is_some()),
            reading(&changed)
        );

        // a validator's BLS key is derived from its identity key; with it goes a proof that its holder has the secret
        use {super::{hash, Keypair, Signer}, blst::min_pk::SecretKey};
        const PROOF: &[u8] = b"BLS_POP_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_";
        let identity = Keypair::new_from_array(hash("a validator"));
        let secret = SecretKey::key_gen(identity.sign_message(b"bls-key-derive-alpenglow").as_ref(), &[]).unwrap();
        let key = secret.sk_to_pk();
        let said = |account: &[u8]| [b"ALPENGLOW".as_ref(), account, &key.compress()].concat();
        let proof = secret.sign(&said(identity.pubkey().as_ref()), PROOF, &[]);
        let holds = |account: &[u8]| proof.verify(true, &said(account), PROOF, &[], &key, true) == blst::BLST_ERROR::BLST_SUCCESS;
        println!("the BLS key of identity {}: {}", identity.pubkey(), hex(&key.compress()));
        println!("its proof of holding it, for a vote account at that address: {}", hex(&proof.compress()));
        println!("which holds: {}; for another account: {}", holds(identity.pubkey().as_ref()), holds(&hash("a validator")));
    }
}

/// The reference for tests/zkproof.lean: proofs made by the library the validators use, checked by
/// Agave's ZK ElGamal proof program.
#[cfg(feature = "zk")]
mod zk {
    use {
        super::*,
        curve25519_dalek::scalar::Scalar,
        solana_zk_sdk::{
            encryption::{
                elgamal::ElGamalKeypair,
                grouped_elgamal::GroupedElGamal,
                pedersen::{Pedersen, PedersenOpening},
            },
            zk_elgamal_proof_program::*,
        },
    };

    const PROGRAM: Address = address!("ZkE1Gama1Proof11111111111111111111111111111");

    /// Writes proofs of every kind to `file`, each as its kind, its length in two bytes, and its
    /// bytes (what it is about, then the proof). Proofs are made with fresh randomness, so every
    /// run writes a different file; tests/zkproofs.bin is one such run, kept.
    pub fn make(file: &str) {
        let mut out = Vec::new();
        let mut put = |kind: u8, bytes: &[u8]| {
            out.push(kind);
            out.extend_from_slice(&(bytes.len() as u16).to_le_bytes());
            out.extend_from_slice(bytes);
        };
        let (first, second, third) = (ElGamalKeypair::new_rand(), ElGamalKeypair::new_rand(), ElGamalKeypair::new_rand());
        let amount = 55u64;

        let nothing = first.pubkey().encrypt(0u64);
        put(1, bytemuck::bytes_of(&build_zero_ciphertext_proof_data(&first, &nothing).unwrap()));

        let ciphertext = first.pubkey().encrypt(amount);
        let opening = PedersenOpening::new_rand();
        let other = second.pubkey().encrypt_with(amount, &opening);
        put(2, bytemuck::bytes_of(&build_ciphertext_ciphertext_equality_proof_data(&first, second.pubkey(), &ciphertext, &other, &opening, amount).unwrap()));

        let (commitment, opening) = Pedersen::new(amount);
        put(3, bytemuck::bytes_of(&build_ciphertext_commitment_equality_proof_data(&first, &ciphertext, &commitment, &opening, amount).unwrap()));

        put(4, bytemuck::bytes_of(&build_pubkey_validity_proof_data(&first).unwrap()));

        // a fee of 4% of 1, rounded up to 1, below the cap of 3; then a fee that is the cap
        let (base, base_opening) = Pedersen::new(1u64);
        let (fee, fee_opening) = Pedersen::new(1u64);
        let rate = Scalar::from(400u64);
        let delta = &fee * Scalar::from(10_000u64) - &base * &rate;
        let delta_opening = &fee_opening * &Scalar::from(10_000u64) - &base_opening * &rate;
        let (claimed, claimed_opening) = Pedersen::new(9_600u64);
        put(5, bytemuck::bytes_of(&build_percentage_with_cap_proof_data(&fee, &fee_opening, 1, &delta, &delta_opening, 9_600, &claimed, &claimed_opening, 3).unwrap()));
        let (fee, fee_opening) = Pedersen::new(3u64);
        let (delta, delta_opening) = Pedersen::new(100u64);
        let (claimed, claimed_opening) = Pedersen::new(100u64);
        put(5, bytemuck::bytes_of(&build_percentage_with_cap_proof_data(&fee, &fee_opening, 3, &delta, &delta_opening, 100, &claimed, &claimed_opening, 3).unwrap()));

        // amounts that just fit their bits: 64 bits in four parts, 128 in eight, 256 in four
        let committed = |amounts: &[u64]| amounts.iter().map(|a| Pedersen::new(*a)).collect::<Vec<_>>();
        let pairs = committed(&[255, 0, 65_535, u32::MAX as u64]);
        put(6, bytemuck::bytes_of(&build_batched_range_proof_u64_data(pairs.iter().map(|p| &p.0).collect(), vec![255, 0, 65_535, u32::MAX as u64],
            vec![8, 8, 16, 32], pairs.iter().map(|p| &p.1).collect()).unwrap()));
        let amounts = [65_535u64, 77, 99, 0, 11, 33, 1, 40_000];
        let pairs = committed(&amounts);
        put(7, bytemuck::bytes_of(&build_batched_range_proof_u128_data(pairs.iter().map(|p| &p.0).collect(), amounts.to_vec(),
            vec![16; 8], pairs.iter().map(|p| &p.1).collect()).unwrap()));
        let amounts = [u64::MAX, 1, 0, 1 << 63];
        let pairs = committed(&amounts);
        put(8, bytemuck::bytes_of(&build_batched_range_proof_u256_data(pairs.iter().map(|p| &p.0).collect(), amounts.to_vec(),
            vec![64; 4], pairs.iter().map(|p| &p.1).collect()).unwrap()));

        let (low, high) = (PedersenOpening::new_rand(), PedersenOpening::new_rand());
        let (p1, p2, p3) = (first.pubkey(), second.pubkey(), third.pubkey());
        let two = GroupedElGamal::encrypt_with([p1, p2], amount, &low);
        put(9, bytemuck::bytes_of(&build_grouped_ciphertext_2_handles_validity_proof_data(p1, p2, &two, amount, &low).unwrap()));
        let two_high = GroupedElGamal::encrypt_with([p1, p2], 7u64, &high);
        put(10, bytemuck::bytes_of(&build_batched_grouped_ciphertext_2_handles_validity_proof_data(p1, p2, &two, &two_high, amount, 7, &low, &high).unwrap()));
        let three = GroupedElGamal::encrypt_with([p1, p2, p3], amount, &low);
        put(11, bytemuck::bytes_of(&build_grouped_ciphertext_3_handles_validity_proof_data(p1, p2, p3, &three, amount, &low).unwrap()));
        let three_high = GroupedElGamal::encrypt_with([p1, p2, p3], 7u64, &high);
        put(12, bytemuck::bytes_of(&build_batched_grouped_ciphertext_3_handles_validity_proof_data(p1, p2, p3, &three, &three_high, amount, 7, &low, &high).unwrap()));
        std::fs::write(file, out).unwrap();
    }

    fn proof(data: &[u8], accounts: Vec<AccountMeta>) -> Instruction {
        Instruction { program_id: PROGRAM, accounts, data: data.to_vec() }
    }

    fn with_kind(kind: u8, bytes: &[u8]) -> Vec<u8> {
        [&[kind][..], bytes].concat()
    }

    /// Runs the transactions of tests/zkproof.lean on Agave, with the proofs in `file`.
    pub fn run(file: &str) {
        let bytes = std::fs::read(file).unwrap();
        let mut records = Vec::new();
        let mut at = 0;
        while at < bytes.len() {
            let size = u16::from_le_bytes([bytes[at + 1], bytes[at + 2]]) as usize;
            records.push((bytes[at], bytes[at + 3..at + 3 + size].to_vec()));
            at += 3 + size;
        }
        let mut svm = LiteSVM::new();
        let wallet = |lamports| Account { lamports, owner: SYSTEM, ..Default::default() };
        let payer_keys = Keypair::new_from_array(hash("payer"));
        let alice_keys = Keypair::new_from_array(hash("alice"));
        svm.set_account(payer_keys.pubkey(), wallet(10_000_000_000)).unwrap();
        svm.set_account(alice_keys.pubkey(), wallet(2_000_000_000)).unwrap();
        // an account that holds a proof (the third of the file) after seven other bytes
        let held = Address::new_from_array(hash("held"));
        svm.set_account(held, Account { lamports: 10_000_000, owner: SYSTEM, data: [&[9u8; 7][..], &records[2].1].concat(), ..Default::default() }).unwrap();
        println!("blockhash {}", svm.latest_blockhash());
        let mut chain = Chain { svm, payer: payer_keys, alice: alice_keys };
        let payer = chain.payer.pubkey();
        let alice = chain.alice.pubkey();
        let alice_keys = Keypair::new_from_array(hash("alice"));

        // --- every kind of proof: as made, with a bit of the proof changed, with a bit of what it is about changed
        for (number, (kind, bytes)) in records.iter().enumerate() {
            chain.signed(&format!("proof {number}, of kind {kind}"), &[], &[unit_limit(400_000), proof(&with_kind(*kind, bytes), vec![])]);
            let mut changed = bytes.clone();
            let last = changed.len() - 40;
            changed[last] ^= 1;
            chain.signed(&format!("proof {number} with a bit of the proof changed"), &[], &[unit_limit(400_000), proof(&with_kind(*kind, &changed), vec![])]);
            let mut changed = bytes.clone();
            changed[5] ^= 1;
            chain.signed(&format!("proof {number} with a bit of what it is about changed"), &[], &[unit_limit(400_000), proof(&with_kind(*kind, &changed), vec![])]);
        }
        chain.signed("a 64-bit range proof on the default budget", &[], &[proof(&with_kind(6, &records[6].1), vec![])]);
        chain.signed("a 256-bit range proof on the default budget", &[], &[proof(&with_kind(8, &records[8].1), vec![])]);
        chain.signed("an instruction with no data", &[], &[proof(&[], vec![])]);
        chain.signed("an instruction of no kind", &[], &[proof(&[13], vec![])]);
        let key_proof = with_kind(4, &records[3].1);
        chain.signed("a proof cut short", &[], &[proof(&key_proof[..96], vec![])]);
        chain.signed("a proof with a byte too many", &[], &[proof(&[&key_proof[..], &[0]].concat(), vec![])]);

        // --- what a proof was about, stored in an account for later instructions to rely on
        let stored_keys = Keypair::new_from_array(hash("stored"));
        let stored = stored_keys.pubkey();
        chain.signed("check a proof and store what it was about", &[&stored_keys], &[create_account(&payer, &stored, 1_343_280, 65, &PROGRAM),
            proof(&key_proof, vec![w(stored), r(alice)])]);
        chain.show("stored", &stored);
        chain.signed("store into it again", &[], &[transfer(&payer, &alice, 1), proof(&key_proof, vec![w(stored), r(alice)])]);
        let wide_keys = Keypair::new_from_array(hash("wide"));
        let wide = wide_keys.pubkey();
        chain.signed("store into an account of another size", &[&wide_keys], &[create_account(&payer, &wide, 1_350_240, 66, &PROGRAM),
            proof(&key_proof, vec![w(wide), r(alice)])]);
        chain.signed("store into an account of another program", &[], &[proof(&key_proof, vec![w(alice), r(payer)])]);
        let blank_keys = Keypair::new_from_array(hash("blank"));
        let blank = blank_keys.pubkey();
        chain.signed("create an account that stores nothing yet", &[&blank_keys], &[create_account(&payer, &blank, 1_343_280, 65, &PROGRAM)]);
        chain.signed("store into it, passed read-only", &[], &[proof(&key_proof, vec![r(blank), r(alice)])]);
        chain.show("blank", &blank);

        // --- a proof read from an account
        let offset = |at: u32| [&[3u8][..], &at.to_le_bytes()].concat();
        chain.signed("a proof read from an account", &[], &[proof(&offset(7), vec![r(held)])]);
        chain.signed("read from the wrong place", &[], &[proof(&offset(6), vec![r(held)])]);
        chain.signed("read past the account's end", &[], &[proof(&offset(8), vec![r(held)])]);
        chain.signed("read from no account", &[], &[proof(&offset(7), vec![])]);
        let third_keys = Keypair::new_from_array(hash("third"));
        let third = third_keys.pubkey();
        chain.signed("read from an account and store", &[&third_keys], &[create_account(&payer, &third, 2_011_440, 161, &PROGRAM),
            proof(&offset(7), vec![r(held), w(third), r(payer)])]);
        chain.show("third", &third);

        // --- closing a stored context: only its authority may, and gets (or directs) the lamports
        chain.signed("someone else closes it", &[], &[proof(&[0], vec![w(stored), w(payer), rs(payer)])]);
        chain.signed("close without the authority signing", &[], &[proof(&[0], vec![w(stored), w(payer), r(alice)])]);
        chain.signed("close into itself", &[&alice_keys], &[proof(&[0], vec![w(stored), w(stored), rs(alice)])]);
        chain.signed("close with too few accounts", &[], &[proof(&[0], vec![w(stored), w(alice)])]);
        chain.signed("close an account that stores nothing", &[&alice_keys], &[proof(&[0], vec![w(blank), w(alice), rs(alice)])]);
        chain.signed("close an account of another program", &[&alice_keys], &[proof(&[0], vec![w(held), w(alice), rs(alice)])]);
        chain.signed("close into a read-only account", &[&alice_keys], &[proof(&[0], vec![w(stored), r(held), rs(alice)])]);
        chain.signed("the authority closes it", &[&alice_keys], &[proof(&[0], vec![w(stored), w(alice), rs(alice)])]);
        chain.show("stored", &stored);
        chain.signed("the payer closes the other, to alice", &[], &[proof(&[0], vec![w(third), w(alice), rs(payer)])]);
        chain.show("third", &third);
    }
}

/// The reference for tests/vote.lean: what is left of the vote program, on Agave with the features
/// mainnet has switched on.
#[cfg(feature = "vote")]
mod vote {
    use {
        super::*,
        blstrs::{G1Projective, G2Projective, Scalar},
        group::{Curve, Group},
        solana_clock::Clock,
    };

    const VOTE: Address = address!("Vote111111111111111111111111111111111111111");
    const SIZE: u64 = 3762;
    const RENT_FOR_IT: u64 = 27_074_400;

    fn ix(tag: u32, fields: &[&[u8]], accounts: Vec<AccountMeta>) -> Instruction {
        let mut data = tag.to_le_bytes().to_vec();
        for field in fields {
            data.extend_from_slice(field);
        }
        Instruction { program_id: VOTE, accounts, data }
    }

    /// A BLS key and the proof that its holder has the secret, for a vote account.
    fn bls(secret: u64, account: &Address) -> Vec<u8> {
        let s = Scalar::from(secret);
        let key = (G1Projective::generator() * s).to_affine().to_compressed();
        let message = [b"ALPENGLOW".as_ref(), account.as_ref(), &key].concat();
        let proof = (G2Projective::hash_to_curve(&message, b"BLS_POP_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_", &[]) * s).to_affine().to_compressed();
        [&key[..], &proof[..]].concat()
    }

    /// A vote account as accounts were laid out before the present layout: 2 is the one before,
    /// 1 the one before that (votes of 12 bytes, 31 bytes shorter).
    fn older(layout: u32, node: &Address, withdrawer: &Address, voter: &Address) -> Vec<u8> {
        let mut d = layout.to_le_bytes().to_vec();
        d.extend_from_slice(node.as_ref());
        d.extend_from_slice(withdrawer.as_ref());
        d.push(9);
        d.extend_from_slice(&2u64.to_le_bytes());
        for (slot, confirmations) in [(100u64, 2u32), (101, 1)] {
            if layout == 2 {
                d.push(1);
            }
            d.extend_from_slice(&slot.to_le_bytes());
            d.extend_from_slice(&confirmations.to_le_bytes());
        }
        d.push(1);
        d.extend_from_slice(&99u64.to_le_bytes());
        d.extend_from_slice(&1u64.to_le_bytes());
        d.extend_from_slice(&3u64.to_le_bytes());
        d.extend_from_slice(voter.as_ref());
        d.extend_from_slice(&[0u8; 1536]);
        d.extend_from_slice(&31u64.to_le_bytes());
        d.push(1);
        d.extend_from_slice(&2u64.to_le_bytes());
        for (epoch, credits, before) in [(3u64, 500u64, 0u64), (4, 900, 500)] {
            d.extend_from_slice(&epoch.to_le_bytes());
            d.extend_from_slice(&credits.to_le_bytes());
            d.extend_from_slice(&before.to_le_bytes());
        }
        d.extend_from_slice(&101u64.to_le_bytes());
        d.extend_from_slice(&1_700_000_000u64.to_le_bytes());
        d.resize(if layout == 1 { 3731 } else { 3762 }, 0);
        d
    }

    pub fn run() {
        // mainnet's features, as far as the vote program asks: BLS keys, commissions in hundredths of a
        // percent and their collectors, but no commission on block fees and no second way of setting up
        let mut features = LiteSVM::mainnet_feature_set();
        for id in [agave_feature_set::bls_pubkey_management_in_vote_account::id(), agave_feature_set::commission_rate_in_basis_points::id(),
            agave_feature_set::custom_commission_collector::id(), agave_feature_set::delay_commission_updates::id(),
            agave_feature_set::deprecate_legacy_vote_ixs::id()] {
            features.activate(&id, 0);
        }
        features.deactivate(&agave_feature_set::block_revenue_sharing::id());
        features.deactivate(&agave_feature_set::vote_account_initialize_v2::id());
        let mut svm = LiteSVM::default().with_feature_set(features).with_builtins().with_lamports(1_000_000_000_000_000)
            .with_sysvars().with_feature_accounts().with_default_programs().with_sigverify(true).with_blockhash_check(true);
        let wallet = |lamports| Account { lamports, owner: SYSTEM, ..Default::default() };
        let keys = |name: &str| Keypair::new_from_array(hash(name));
        let (payer_keys, alice_keys, node_keys, voter_keys, withdrawer_keys) = (keys("payer"), keys("alice"), keys("node"), keys("voter"), keys("withdrawer"));
        let (vote_keys, second_keys, next_keys, other_node_keys) = (keys("vote"), keys("second"), keys("next"), keys("other node"));
        let (payer, alice, node, voter, withdrawer) = (payer_keys.pubkey(), alice_keys.pubkey(), node_keys.pubkey(), voter_keys.pubkey(), withdrawer_keys.pubkey());
        let (vote, second, next, other_node) = (vote_keys.pubkey(), second_keys.pubkey(), next_keys.pubkey(), other_node_keys.pubkey());
        svm.set_account(payer, wallet(10_000_000_000)).unwrap();
        svm.set_account(alice, wallet(2_000_000_000)).unwrap();
        let (poor, rich) = (Address::new_from_array(hash("poor")), Address::new_from_array(hash("rich")));
        svm.set_account(poor, wallet(500_000)).unwrap();
        svm.set_account(rich, wallet(5_000_000)).unwrap();
        // three accounts nobody has touched since the layouts before the present one
        let (old, older_still, short_of_rent) = (Address::new_from_array(hash("old")), Address::new_from_array(hash("older still")), Address::new_from_array(hash("short of rent")));
        svm.set_account(old, Account { lamports: 30_000_000, owner: VOTE, data: older(2, &node, &withdrawer, &voter), ..Default::default() }).unwrap();
        svm.set_account(older_still, Account { lamports: 30_000_000, owner: VOTE, data: older(1, &node, &withdrawer, &voter), ..Default::default() }).unwrap();
        svm.set_account(short_of_rent, Account { lamports: 26_858_640, owner: VOTE, data: older(1, &node, &withdrawer, &voter), ..Default::default() }).unwrap();
        svm.set_sysvar(&Clock { slot: 0, epoch_start_timestamp: 0, epoch: 5, leader_schedule_epoch: 6, unix_timestamp: 0 });
        println!("blockhash {}", svm.latest_blockhash());
        let mut chain = Chain { svm, payer: payer_keys, alice: alice_keys };
        let alice_keys = keys("alice");
        let init = |commission: u8| [node.as_ref(), voter.as_ref(), withdrawer.as_ref(), &[commission]].concat();

        // --- setting a vote account up: the node it votes for must sign
        chain.signed("set up a vote account", &[&vote_keys, &node_keys], &[create_account(&payer, &vote, RENT_FOR_IT, SIZE, &VOTE),
            ix(0, &[&init(7)], vec![w(vote), r(RENT), r(CLOCK), rs(node)])]);
        chain.show("vote", &vote);
        chain.signed("set it up again", &[&node_keys], &[ix(0, &[&init(8)], vec![w(vote), r(RENT), r(CLOCK), rs(node)])]);
        chain.signed("set one up without the node signing", &[&second_keys], &[create_account(&payer, &second, RENT_FOR_IT, SIZE, &VOTE),
            ix(0, &[&init(7)], vec![w(second), r(RENT), r(CLOCK), r(node)])]);
        chain.signed("an account a byte too small", &[&second_keys, &node_keys], &[create_account(&payer, &second, RENT_FOR_IT, SIZE - 1, &VOTE),
            ix(0, &[&init(7)], vec![w(second), r(RENT), r(CLOCK), rs(node)])]);
        chain.signed("an account a lamport short of its rent", &[&second_keys, &node_keys], &[create_account(&payer, &second, RENT_FOR_IT - 1, SIZE, &VOTE),
            ix(0, &[&init(7)], vec![w(second), r(RENT), r(CLOCK), rs(node)])]);
        chain.signed("the clock where the rent should be", &[&second_keys, &node_keys], &[create_account(&payer, &second, RENT_FOR_IT, SIZE, &VOTE),
            ix(0, &[&init(7)], vec![w(second), r(CLOCK), r(CLOCK), rs(node)])]);
        chain.signed("no clock", &[&second_keys], &[create_account(&payer, &second, RENT_FOR_IT, SIZE, &VOTE),
            ix(0, &[&init(7)], vec![w(second), r(RENT)])]);
        chain.signed("no accounts at all", &[], &[ix(0, &[&init(7)], vec![])]);
        chain.signed("an account of another program", &[], &[ix(5, &[&[1]], vec![w(alice)])]);
        chain.signed("data cut short", &[&node_keys], &[ix(0, &[&init(7)[..96]], vec![w(vote), r(RENT), r(CLOCK), rs(node)])]);

        // --- a new withdrawer, a new voter
        let authorize = |authorized: &Address, kind: u32, signer: Address| ix(1, &[authorized.as_ref(), &kind.to_le_bytes()], vec![w(vote), r(CLOCK), rs(signer)]);
        chain.signed("the withdrawer names alice withdrawer", &[&withdrawer_keys], &[authorize(&alice, 1, withdrawer)]);
        chain.show("vote", &vote);
        chain.signed("the old withdrawer tries again", &[&withdrawer_keys], &[authorize(&withdrawer, 1, withdrawer)]);
        chain.signed("the voter names the next voter", &[&voter_keys], &[authorize(&next, 0, voter)]);
        chain.show("vote", &vote);
        chain.signed("and another for the same epoch", &[&voter_keys], &[authorize(&node, 0, voter)]);
        chain.signed("someone else names a voter", &[&node_keys], &[authorize(&node, 0, node)]);
        chain.signed("a kind of authority there is not", &[&voter_keys], &[authorize(&node, 3, voter)]);
        chain.signed("no clock for it", &[], &[ix(1, &[node.as_ref(), &0u32.to_le_bytes()], vec![w(vote)])]);
        chain.signed("the rent where the clock should be", &[&voter_keys], &[ix(1, &[node.as_ref(), &0u32.to_le_bytes()], vec![w(vote), r(RENT), rs(voter)])]);
        chain.svm.set_sysvar(&Clock { slot: 0, epoch_start_timestamp: 0, epoch: 8, leader_schedule_epoch: 9, unix_timestamp: 0 });
        chain.signed("three epochs on, the old voter names one", &[&voter_keys], &[authorize(&alice, 0, voter)]);
        chain.signed("the next voter does", &[&next_keys], &[authorize(&voter, 0, next)]);
        chain.show("vote", &vote);

        // --- a voter with a BLS key: the key comes with a proof that its holder has the secret
        let with_key = |authorized: &Address, key_and_proof: &[u8], signer: Address| ix(1, &[authorized.as_ref(), &2u32.to_le_bytes(), key_and_proof],
            vec![w(vote), r(CLOCK), rs(signer)]);
        chain.signed("a proof made for another account", &[&alice_keys], &[with_key(&node, &bls(77, &second), alice)]);
        chain.signed("a proof with a bit changed", &[&alice_keys], &[with_key(&node, &{ let mut b = bls(77, &vote); b[140] ^= 1; b }, alice)]);
        chain.signed("a key that is no point", &[&alice_keys], &[with_key(&node, &{ let mut b = bls(77, &vote); b[1] ^= 1; b }, alice)]);
        chain.signed("a key and proof on too small a budget", &[&alice_keys], &[unit_limit(30_000), with_key(&node, &bls(77, &vote), alice)]);
        chain.signed("the epoch after next is taken", &[&alice_keys], &[with_key(&node, &bls(76, &vote), alice)]);
        chain.svm.set_sysvar(&Clock { slot: 0, epoch_start_timestamp: 0, epoch: 9, leader_schedule_epoch: 10, unix_timestamp: 0 });
        chain.signed("an epoch later, a voter with a BLS key", &[&alice_keys], &[with_key(&node, &bls(77, &vote), alice)]);
        chain.show("vote", &vote);
        chain.svm.set_sysvar(&Clock { slot: 0, epoch_start_timestamp: 0, epoch: 12, leader_schedule_epoch: 13, unix_timestamp: 0 });
        chain.signed("now a voter without one is refused", &[&alice_keys], &[authorize(&next, 0, alice)]);
        chain.signed("another key replaces it, by the voter", &[&node_keys], &[with_key(&next, &bls(78, &vote), node)]);
        chain.show("vote", &vote);

        // --- where the new authority must sign too
        let checked = |kind: u32, accounts: Vec<AccountMeta>| ix(7, &[&kind.to_le_bytes()], accounts);
        chain.signed("a withdrawer who signs for it", &[&alice_keys, &withdrawer_keys], &[checked(1, vec![w(vote), r(CLOCK), rs(alice), rs(withdrawer)])]);
        chain.signed("one who does not", &[&withdrawer_keys], &[checked(1, vec![w(vote), r(CLOCK), rs(withdrawer), r(alice)])]);
        chain.signed("too few accounts for it", &[&withdrawer_keys], &[checked(1, vec![w(vote), r(CLOCK), rs(withdrawer)])]);

        // --- an authority that is an address derived from a base key and a seed
        let derived = with_seed(&payer, "treasury", &SYSTEM);
        chain.signed("the withdrawer names a derived address", &[&withdrawer_keys], &[authorize(&derived, 1, withdrawer)]);
        let seeded = |tag: u32, seed: &str, new: Option<&Address>, accounts: Vec<AccountMeta>| ix(tag, &[&1u32.to_le_bytes(), SYSTEM.as_ref(), &text(seed),
            new.map(|a| a.as_ref()).unwrap_or(&[])], accounts);
        chain.signed("the wrong seed", &[], &[seeded(10, "treasure", Some(&alice), vec![w(vote), r(CLOCK), rs(payer)])]);
        chain.signed("a seed too long", &[], &[seeded(10, "a seed that is much longer than is allowed", Some(&alice), vec![w(vote), r(CLOCK), rs(payer)])]);
        chain.signed("the base does not sign", &[], &[transfer(&payer, &alice, 1), seeded(10, "treasury", Some(&alice), vec![w(vote), r(CLOCK), r(alice)])]);
        chain.signed("the base signs: alice is withdrawer again", &[], &[seeded(10, "treasury", Some(&alice), vec![w(vote), r(CLOCK), rs(payer)])]);
        chain.signed("back to the derived address", &[&alice_keys], &[authorize(&derived, 1, alice)]);
        chain.signed("derived, and the new one signs", &[&withdrawer_keys], &[seeded(11, "treasury", None, vec![w(vote), r(CLOCK), rs(payer), rs(withdrawer)])]);
        chain.show("vote", &vote);

        // --- a new node; commissions and who collects them
        chain.signed("a new node, which must sign", &[&withdrawer_keys], &[ix(4, &[], vec![w(vote), r(other_node), rs(withdrawer)])]);
        chain.signed("it signs, the withdrawer does not", &[&other_node_keys], &[ix(4, &[], vec![w(vote), rs(other_node), r(withdrawer)])]);
        chain.signed("both sign", &[&withdrawer_keys, &other_node_keys], &[ix(4, &[], vec![w(vote), rs(other_node), rs(withdrawer)])]);
        chain.signed("no node named", &[], &[ix(4, &[], vec![w(vote)])]);
        chain.signed("a commission of 10 percent", &[&withdrawer_keys], &[ix(5, &[&[10]], vec![w(vote), rs(withdrawer)])]);
        chain.signed("without the withdrawer", &[], &[ix(5, &[&[11]], vec![w(vote), r(withdrawer)])]);
        chain.signed("a commission of 12.34 percent", &[&withdrawer_keys], &[ix(18, &[&1234u16.to_le_bytes(), &0u32.to_le_bytes()], vec![w(vote), rs(withdrawer)])]);
        chain.signed("a commission on block fees", &[&withdrawer_keys], &[ix(18, &[&1234u16.to_le_bytes(), &1u32.to_le_bytes()], vec![w(vote), rs(withdrawer)])]);
        chain.show("vote", &vote);
        let collector = |kind: u32, to: AccountMeta| ix(17, &[&kind.to_le_bytes()], vec![w(vote), to, rs(withdrawer)]);
        chain.signed("alice collects the rewards' commission", &[&withdrawer_keys], &[collector(0, w(alice))]);
        chain.signed("and the block fees", &[&withdrawer_keys], &[collector(1, w(alice))]);
        chain.signed("a collector passed read-only", &[&withdrawer_keys], &[collector(0, r(rich))]);
        chain.signed("a collector that is not a plain account", &[&withdrawer_keys], &[collector(0, w(old))]);
        chain.signed("a collector that could not pay its rent", &[&withdrawer_keys], &[collector(0, w(poor))]);
        chain.signed("the account itself collects", &[&withdrawer_keys], &[collector(0, w(vote))]);
        chain.show("vote", &vote);

        // --- accounts in the layouts before: withdrawn from as they are, brought up to date when changed
        let withdraw = |from: Address, lamports: u64| ix(3, &[&lamports.to_le_bytes()], vec![w(from), w(alice), rs(withdrawer)]);
        chain.signed("withdraw from an account in the old layout", &[&withdrawer_keys], &[withdraw(old, 1_000_000)]);
        chain.show("old", &old);
        chain.signed("withdraw below its rent", &[&withdrawer_keys], &[withdraw(old, 2_000_000)]);
        chain.signed("change its commission", &[&withdrawer_keys], &[ix(5, &[&[20]], vec![w(old), rs(withdrawer)])]);
        chain.show("old", &old);
        chain.signed("give the older one a voter", &[&voter_keys], &[ix(1, &[next.as_ref(), &0u32.to_le_bytes()], vec![w(older_still), r(CLOCK), rs(voter)])]);
        chain.show("older still", &older_still);
        chain.signed("one that cannot pay for growing", &[&withdrawer_keys], &[ix(5, &[&[20]], vec![w(short_of_rent), rs(withdrawer)])]);
        chain.svm.set_sysvar(&Clock { slot: 0, epoch_start_timestamp: 0, epoch: 5, leader_schedule_epoch: 6, unix_timestamp: 0 });
        chain.signed("empty an account whose credits are fresh", &[&withdrawer_keys], &[withdraw(short_of_rent, 26_858_640)]);
        chain.svm.set_sysvar(&Clock { slot: 0, epoch_start_timestamp: 0, epoch: 12, leader_schedule_epoch: 13, unix_timestamp: 0 });
        chain.signed("withdraw more than there is", &[&withdrawer_keys], &[withdraw(short_of_rent, 26_858_641)]);
        chain.signed("withdraw without the withdrawer", &[], &[ix(3, &[&1u64.to_le_bytes()], vec![w(old), w(alice), r(withdrawer)])]);
        chain.signed("withdraw to nowhere", &[], &[ix(3, &[&1u64.to_le_bytes()], vec![w(old)])]);
        chain.signed("empty it, its credits long past", &[&withdrawer_keys], &[transfer(&payer, &alice, 2), withdraw(short_of_rent, 26_858_640)]);
        chain.show("short of rent", &short_of_rent);

        // --- what the program no longer does
        chain.signed("a vote, as votes were sent", &[&voter_keys], &[ix(2, &[&1u64.to_le_bytes(), &100u64.to_le_bytes(), &[0u8; 32], &[0]], vec![w(vote), r(CLOCK), r(CLOCK), rs(voter)])]);
        chain.signed("setting up the newer way", &[], &[ix(16, &[&[0u8; 244]], vec![w(vote), rs(payer), w(alice), w(alice)])]);
        chain.signed("a deposit for delegators", &[], &[ix(19, &[&5u64.to_le_bytes()], vec![w(vote), ws(payer)])]);
        chain.signed("an instruction there is not", &[], &[ix(20, &[], vec![w(vote)])]);
    }
}

/// The reference for tests/memory.lean: where a program's memory ends, on Agave with accounts mapped
/// into it the way mainnet now does.
#[cfg(feature = "vote")]
mod memory {
    use super::*;

    pub const DOES: [&str; 16] = ["reads the last byte", "reads the byte after the last", "reads eight bytes across the end",
        "reads the last byte of the room", "reads what follows the room", "writes a byte back as it is",
        "writes into the room and reads elsewhere in it", "writes into the room and grows by a byte",
        "writes eight bytes across the end and grows", "grows without writing, then reads", "copies its data out by system call",
        "copies across the end by system call", "fills across the end by system call and grows",
        "copies from its header into its data by system call", "reads an address where nothing is", "does something else"];

    pub fn run(file: &str) {
        let mut features = LiteSVM::mainnet_feature_set();
        features.activate(&agave_feature_set::virtual_address_space_adjustments::id(), 0);
        features.activate(&agave_feature_set::account_data_direct_mapping::id(), 0);
        let mut svm = LiteSVM::default().with_feature_set(features).with_builtins().with_lamports(1_000_000_000_000_000)
            .with_sysvars().with_feature_accounts().with_default_programs().with_sigverify(true).with_blockhash_check(true);
        let probe = Address::new_from_array(hash("memory probe"));
        svm.add_program(probe, &std::fs::read(file).unwrap()).unwrap();
        let wallet = |lamports| Account { lamports, owner: SYSTEM, ..Default::default() };
        let payer_keys = Keypair::new_from_array(hash("payer"));
        let alice_keys = Keypair::new_from_array(hash("alice"));
        svm.set_account(payer_keys.pubkey(), wallet(10_000_000_000)).unwrap();
        svm.set_account(alice_keys.pubkey(), wallet(2_000_000_000)).unwrap();
        println!("blockhash {}", svm.latest_blockhash());
        let mut chain = Chain { svm, payer: payer_keys, alice: alice_keys };
        let someone = Address::new_from_array(hash("someone"));
        for (kind, owner, writable) in [("its own account", probe, true), ("its own account, read-only", probe, false), ("another program's account", someone, true)] {
            let target = Address::new_from_array(hash(kind));
            for mode in 0..16u8 {
                // the account as it was, every time: 16 bytes, 1 to 16
                chain.svm.set_account(target, Account { lamports: 1_000_000_000, owner, data: (1..=16).collect(), ..Default::default() }).unwrap();
                let meta = if writable { w(target) } else { r(target) };
                chain.signed(&format!("{kind}: {}", DOES[mode as usize]), &[], &[Instruction { program_id: probe, accounts: vec![meta], data: vec![mode] }]);
                chain.show("the account", &target);
            }
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        #[cfg(feature = "bls")]
        Some("bls") => bls::report(),
        #[cfg(feature = "vote")]
        Some("vote") => vote::run(),
        #[cfg(feature = "vote")]
        Some("memory") if args.len() == 3 => memory::run(&args[2]),
        #[cfg(feature = "zk")]
        Some("zkproof-make") if args.len() == 3 => zk::make(&args[2]),
        #[cfg(feature = "zk")]
        Some("zkproof") if args.len() == 3 => zk::run(&args[2]),
        Some("versions") if args.len() >= 3 => versions(&args[2..]),
        Some("builtins") if args.len() == 4 => builtins(&args[2], &args[3]),
        Some("verifier") if args.len() == 6 => verifier(&args[2..]),
        Some("anchor") if args.len() >= 3 => args[2..].iter().for_each(|file| anchor(file)),
        Some("transaction") if args.len() == 4 => transaction(&args[2], &args[3]),
        Some("syscalls") if args.len() == 3 => syscalls(&args[2]),
        _ => {
            eprintln!("usage: oracle anchor anchor_vault.so\n       oracle transaction sysvar_probe.so counter.so\n       oracle versions probe.so...");
            std::process::exit(2);
        }
    }
}
