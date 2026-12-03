//! Writes `syscall_probe.so`: an sBPF v0 program assembled here, instruction by instruction, with
//! no compiler and no dependencies. Each value of its one byte of instruction data makes it do one
//! thing that Agave's runtime refuses or allows for a reason of its own: limits on the system calls'
//! arguments, buffers that overlap, pointers that are not aligned, the memory below and between the
//! read-only sections, and the programs another program may not call. `tests/syscalls.lean` runs it
//! on this repository's machine and `oracle syscalls` on Agave's; the two reports must be the same.
//!
//!     cargo run --release --manifest-path tests/programs/syscall-probe/Cargo.toml -- tests/programs/syscall_probe.so
//!
//! The file is laid out as Solana's linker lays out a program: code, then the dynamic symbols and
//! their names, then the constants, then what the loader needs to find the system calls by name.
//! The symbols sit between the code and the constants on purpose: what a program reads there is
//! the question of one of the modes.

use std::collections::BTreeMap;

const RO: u64 = 0x1_0000_0000; // where the read-only sections are, in a program's address space
const HEAP: u64 = 0x3_0000_0000;
const INPUT: u64 = 0x4_0000_0000;
// the modes from this one on are given two accounts: alice (writable, not a signer, no data), then the
// system program. In the input alice's key is at 16, her owner at 48, her balance at 80, her data at 96;
// the system program's record starts at 10344.
const FIRST_WITH_ACCOUNT: usize = 52;
const SECOND_ACCOUNT: u64 = 10344;

// what each mode does, in order; the oracle and the Lean test print these
pub const MODES: &[&str] = &[
    "logs a message",
    "logs bytes that are not UTF-8",
    "logs UTF-8 of two and three bytes",
    "derives an address from 16 seeds",
    "derives an address from 17 seeds",
    "derives an address from a seed of 33 bytes",
    "finds an address from 17 seeds",
    "logs 64 fields of data",
    "logs 65 fields of data",
    "copies 8 bytes onto themselves shifted by one",
    "copies 8 bytes to just after themselves",
    "moves 8 bytes onto themselves shifted by one",
    "gets return data into a buffer that overlaps the program id",
    "finds an address, with the bump inside the address",
    "finds an address from one seed",
    "gets the clock to an address that is not aligned",
    "derives an address, with the seeds at an address that is not aligned",
    "reads the first byte of the read-only region",
    "reads a byte between the code and the constants",
    "reads the byte after the constants",
    "calls the upgradeable loader to write a buffer",
    "calls the upgradeable loader to upgrade",
    "calls the second BPF loader",
    "calls the system program with 10,240 bytes of data",
    "calls the system program with 10,241 bytes of data",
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

fn base58(s: &str) -> [u8; 32] {
    const ALPHABET: &[u8] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let mut n = [0u8; 32];
    for c in s.bytes() {
        let mut carry = ALPHABET.iter().position(|&a| a == c).expect("base58") as u32;
        for b in n.iter_mut().rev() {
            carry += 58 * *b as u32;
            *b = carry as u8;
            carry >>= 8;
        }
        assert_eq!(carry, 0, "base58 value too large");
    }
    n
}

#[derive(Clone, Copy)]
enum Place {
    Rodata(usize),   // an offset in .rodata
    Dynstr(usize),   // an offset in .dynstr
    RodataEnd,       // the first byte after .rodata
    Code(usize),     // an instruction, by its index
}

struct Asm {
    code: Vec<u64>,
    labels: BTreeMap<String, usize>,
    jumps: Vec<(usize, String)>,
    addrs: Vec<(usize, Place)>,
    calls: Vec<(usize, &'static str)>,
    rodata: Vec<u8>,
}

fn insn(opc: u8, dst: u8, src: u8, off: i16, imm: i32) -> u64 {
    opc as u64 | (dst as u64) << 8 | (src as u64) << 12 | (off as u16 as u64) << 16 | (imm as u32 as u64) << 32
}

impl Asm {
    fn put(&mut self, w: u64) {
        self.code.push(w);
    }
    fn label(&mut self, name: &str) {
        self.labels.insert(name.to_string(), self.code.len());
    }
    fn mov(&mut self, dst: u8, imm: i32) {
        self.put(insn(0xb7, dst, 0, 0, imm));
    }
    fn movr(&mut self, dst: u8, src: u8) {
        self.put(insn(0xbf, dst, src, 0, 0));
    }
    fn add(&mut self, dst: u8, imm: i32) {
        self.put(insn(0x07, dst, 0, 0, imm));
    }
    fn lddw(&mut self, dst: u8, v: u64) {
        self.put(insn(0x18, dst, 0, 0, v as u32 as i32));
        self.put(insn(0, 0, 0, 0, (v >> 32) as u32 as i32));
    }
    /// `dst` = the address of `place`, filled in once the layout is known
    fn addr(&mut self, dst: u8, place: Place) {
        self.addrs.push((self.code.len(), place));
        self.lddw(dst, 0);
    }
    fn ro(&mut self, bytes: &[u8]) -> Place {
        while self.rodata.len() % 8 != 0 {
            self.rodata.push(0);
        }
        let at = self.rodata.len();
        self.rodata.extend_from_slice(bytes);
        Place::Rodata(at)
    }
    fn ldxdw(&mut self, dst: u8, src: u8, off: i16) {
        self.put(insn(0x79, dst, src, off, 0));
    }
    /// stores a 64-bit value at r10 + `at`
    fn put64(&mut self, at: i16, v: u64) {
        self.lddw(7, v);
        self.stxdw(10, at, 7);
    }
    /// stores the address r10 + `off` at r10 + `at`
    fn put_stack(&mut self, at: i16, off: i32) {
        self.movr(7, 10);
        self.add(7, off);
        self.stxdw(10, at, 7);
    }
    /// stores the address of `place` at r10 + `at`
    fn put_place(&mut self, at: i16, place: Place) {
        self.addr(7, place);
        self.stxdw(10, at, 7);
    }
    /// copies `words` words from the address `from` to r10 + `to`
    fn copy(&mut self, from: u64, to: i16, words: i16) {
        self.lddw(8, from);
        for k in 0..words {
            self.ldxdw(9, 8, 8 * k);
            self.stxdw(10, to + 8 * k, 9);
        }
    }
    fn ldxb(&mut self, dst: u8, src: u8, off: i16) {
        self.put(insn(0x71, dst, src, off, 0));
    }
    fn stxdw(&mut self, dst: u8, off: i16, src: u8) {
        self.put(insn(0x7b, dst, src, off, 0));
    }
    fn stdw(&mut self, dst: u8, off: i16, imm: i32) {
        self.put(insn(0x7a, dst, 0, off, imm));
    }
    fn jeq(&mut self, dst: u8, imm: i32, to: &str) {
        self.jumps.push((self.code.len(), to.to_string()));
        self.put(insn(0x15, dst, 0, 0, imm));
    }
    fn call(&mut self, name: &'static str) {
        self.calls.push((self.code.len(), name));
        self.put(insn(0x85, 0, 0, 0, -1));
    }
    fn exit(&mut self) {
        self.mov(0, 0);
        self.put(insn(0x95, 0, 0, 0, 0));
    }
    /// logs a constant string
    fn log(&mut self, text: &[u8]) {
        let p = self.ro(text);
        self.addr(1, p);
        self.mov(2, text.len() as i32);
        self.call("sol_log_");
    }
    /// logs a register as the first of sol_log_64_'s five numbers
    fn log_reg(&mut self, r: u8) {
        self.movr(1, r);
        for k in 2..6 {
            self.mov(k, 0);
        }
        self.call("sol_log_64_");
    }
    /// `count` seeds of `len` bytes each at r10 + `at`, each one pointing at `bytes`
    fn seeds(&mut self, at: i16, count: usize, bytes: Place, len: i32) {
        self.addr(7, bytes);
        for i in 0..count as i16 {
            self.stxdw(10, at + 16 * i, 7);
            self.stdw(10, at + 16 * i + 8, len);
        }
    }
}

fn main() {
    let out = std::env::args().nth(1).expect("usage: syscall-probe OUT.so");
    let mut a = Asm { code: vec![], labels: BTreeMap::new(), jumps: vec![], addrs: vec![], calls: vec![], rodata: vec![] };
    let program_id = a.ro(&[9u8; 32]);
    let one = a.ro(b"x");
    let long_seed = a.ro(&[7u8; 33]);
    let eight = a.ro(b"12345678");

    // r1 points at the input: no accounts, so the data's length is at 8 and its first byte at 16
    a.ldxb(6, 1, 16);
    for m in 0..MODES.len() {
        a.jeq(6, m as i32, &format!("mode{m}"));
    }
    // with an account before the data (alice, who has none), the mode is past her: none of the numbers
    // above matched the first byte of her key, which is where the mode is without accounts
    // after alice comes the system program (the callee, which must be among the caller's accounts), whose
    // record's length depends on its data's: r9 = the instruction's data, past both
    a.ldxdw(9, 1, (SECOND_ACCOUNT + 80) as i16);
    a.add(9, 10343);
    a.put(insn(0x57, 9, 0, 0, -8));
    a.add(9, (SECOND_ACCOUNT + 8) as i32);
    a.put(insn(0x0f, 9, 1, 0, 0));
    a.ldxb(6, 9, 0);
    for m in FIRST_WITH_ACCOUNT..MODES.len() {
        a.jeq(6, m as i32, &format!("mode{m}"));
    }
    a.log(b"no such mode");
    a.exit();

    let mut m = 0;
    let mut next = |a: &mut Asm| {
        a.label(&format!("mode{m}"));
        m += 1;
    };
    next(&mut a); // logs a message
    a.log(b"syscall probe");
    a.exit();
    next(&mut a); // not UTF-8
    a.log(&[0xff, 0xfe, 0x41]);
    a.log(b"after");
    a.exit();
    next(&mut a); // UTF-8
    a.log("\u{e9}\u{20ac}".as_bytes());
    a.exit();
    for count in [16, 17] {
        next(&mut a); // create_program_address with `count` seeds
        a.seeds(-1024, count, one, 0);
        a.movr(1, 10);
        a.add(1, -1024);
        a.mov(2, count as i32);
        a.addr(3, program_id);
        a.movr(4, 10);
        a.add(4, -64);
        a.call("sol_create_program_address");
        a.log_reg(0);
        a.exit();
    }
    next(&mut a); // a seed of 33 bytes
    a.seeds(-1024, 1, long_seed, 33);
    a.movr(1, 10);
    a.add(1, -1024);
    a.mov(2, 1);
    a.addr(3, program_id);
    a.movr(4, 10);
    a.add(4, -64);
    a.call("sol_create_program_address");
    a.log_reg(0);
    a.exit();
    next(&mut a); // find from 17 seeds
    a.seeds(-1024, 17, one, 0);
    a.movr(1, 10);
    a.add(1, -1024);
    a.mov(2, 17);
    a.addr(3, program_id);
    a.movr(4, 10);
    a.add(4, -64);
    a.movr(5, 10);
    a.add(5, -72);
    a.call("sol_try_find_program_address");
    a.log_reg(0);
    a.exit();
    for count in [64, 65] {
        next(&mut a); // log_data with `count` fields of one byte
        a.seeds(-2048, count, one, 1);
        a.movr(1, 10);
        a.add(1, -2048);
        a.mov(2, count as i32);
        a.call("sol_log_data");
        a.log(b"after");
        a.exit();
    }
    for (name, dst, src) in [("sol_memcpy_", -99, -100), ("sol_memcpy_", -92, -100), ("sol_memmove_", -99, -100)] {
        next(&mut a);
        a.movr(1, 10);
        a.add(1, dst);
        a.movr(2, 10);
        a.add(2, src);
        a.mov(3, 8);
        a.call(name);
        a.log(b"after");
        a.exit();
    }
    next(&mut a); // return data into a buffer the program id overlaps
    a.addr(1, eight);
    a.mov(2, 8);
    a.call("sol_set_return_data");
    a.movr(1, 10);
    a.add(1, -100);
    a.mov(2, 8);
    a.movr(3, 10);
    a.add(3, -96);
    a.call("sol_get_return_data");
    a.log_reg(0);
    a.exit();
    for bump in [-60, -72] {
        next(&mut a); // find from one seed; the bump inside the address, then not
        a.seeds(-1024, 1, one, 1);
        a.movr(1, 10);
        a.add(1, -1024);
        a.mov(2, 1);
        a.addr(3, program_id);
        a.movr(4, 10);
        a.add(4, -64);
        a.movr(5, 10);
        a.add(5, bump);
        a.call("sol_try_find_program_address");
        a.log_reg(0);
        a.exit();
    }
    next(&mut a); // the clock to an address that is not aligned
    a.movr(1, 10);
    a.add(1, -99);
    a.call("sol_get_clock_sysvar");
    a.log_reg(0);
    a.exit();
    next(&mut a); // seeds at an address that is not aligned
    a.seeds(-1023, 1, one, 1);
    a.movr(1, 10);
    a.add(1, -1023);
    a.mov(2, 1);
    a.addr(3, program_id);
    a.movr(4, 10);
    a.add(4, -64);
    a.call("sol_create_program_address");
    a.log_reg(0);
    a.exit();
    next(&mut a); // the first byte of the read-only region
    a.lddw(1, RO);
    a.ldxb(6, 1, 0);
    a.log_reg(6);
    a.exit();
    next(&mut a); // a byte of the symbol names, which lie between the code and the constants
    a.addr(1, Place::Dynstr(1));
    a.ldxb(6, 1, 0);
    a.log_reg(6);
    a.exit();
    next(&mut a); // the byte after the constants
    a.addr(1, Place::RodataEnd);
    a.ldxb(6, 1, 0);
    a.log_reg(6);
    a.exit();
    // calls into other programs: a C instruction (program id, accounts, count, data, length) at r10 - 256
    let upgradeable = a.ro(&base58("BPFLoaderUpgradeab1e11111111111111111111111"));
    let second_loader = a.ro(&base58("BPFLoader2111111111111111111111111111111111"));
    let system = a.ro(&[0u8; 32]);
    let write = a.ro(&[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    let upgrade = a.ro(&[3, 0, 0, 0]);
    for (callee, data, len) in [(upgradeable, Some(write), 16), (upgradeable, Some(upgrade), 4), (second_loader, Some(write), 16),
        (system, None, 10240), (system, None, 10241)]
    {
        next(&mut a);
        a.addr(7, callee);
        a.stxdw(10, -256, 7);
        a.stdw(10, -248, 0);
        a.stdw(10, -240, 0);
        match data {
            Some(d) => a.addr(7, d),
            None => a.lddw(7, HEAP),
        }
        a.stxdw(10, -232, 7);
        a.stdw(10, -224, len);
        a.movr(1, 10);
        a.add(1, -256);
        for k in 2..6 {
            a.mov(k, 0);
        }
        a.call("sol_invoke_signed_c");
        a.log_reg(0);
        a.exit();
    }
    // pointers that are not aligned for the type the system call reads or writes there
    for (name, off) in [("sol_get_rent_sysvar", -99), ("sol_get_epoch_rewards_sysvar", -120), ("sol_get_epoch_rewards_sysvar", -128),
        ("sol_get_epoch_schedule_sysvar", -99), ("sol_get_last_restart_slot", -99)]
    {
        next(&mut a);
        a.movr(1, 10);
        a.add(1, off);
        a.call(name);
        a.log_reg(0);
        a.exit();
    }
    next(&mut a); // memcmp's result is an i32
    a.movr(1, 10);
    a.add(1, -200);
    a.movr(2, 10);
    a.add(2, -184);
    a.mov(3, 8);
    a.movr(4, 10);
    a.add(4, -98);
    a.call("sol_memcmp_");
    a.log_reg(0);
    a.exit();
    next(&mut a); // log_data's fields
    a.seeds(-2047, 1, one, 1);
    a.movr(1, 10);
    a.add(1, -2047);
    a.mov(2, 1);
    a.call("sol_log_data");
    a.log(b"after");
    a.exit();
    next(&mut a); // big_mod_exp's parameters: six zero words
    for k in 0..6 {
        a.stdw(10, -99 + 8 * k, 0);
    }
    a.movr(1, 10);
    a.add(1, -99);
    a.movr(2, 10);
    a.add(2, -64);
    a.call("sol_big_mod_exp");
    a.log_reg(0);
    a.exit();
    next(&mut a); // poseidon: BN254 x5, big-endian, one input
    a.seeds(-1023, 1, eight, 8);
    a.mov(1, 0);
    a.mov(2, 0);
    a.movr(3, 10);
    a.add(3, -1023);
    a.mov(4, 1);
    a.movr(5, 10);
    a.add(5, -64);
    a.call("sol_poseidon");
    a.log_reg(0);
    a.exit();
    next(&mut a); // sha256
    a.seeds(-1023, 1, eight, 8);
    a.movr(1, 10);
    a.add(1, -1023);
    a.mov(2, 1);
    a.movr(3, 10);
    a.add(3, -64);
    a.call("sol_sha256");
    a.log_reg(0);
    a.exit();
    // calls to the system program, each with one thing not aligned: the instruction, the signers' seeds, the accounts
    for (at, seeds_at, metas_at) in [(-255, 0, 0), (-256, -511, 0), (-256, 0, -511)] {
        next(&mut a);
        a.addr(7, system);
        a.stxdw(10, at, 7);
        if metas_at != 0 {
            a.movr(7, 10);
            a.add(7, metas_at as i32);
            a.stxdw(10, at + 8, 7);
            a.stdw(10, at + 16, 1);
        } else {
            a.stdw(10, at + 8, 0);
            a.stdw(10, at + 16, 0);
        }
        a.stdw(10, at + 24, 0);
        a.stdw(10, at + 32, 0);
        a.movr(1, 10);
        a.add(1, at as i32);
        a.mov(2, 0);
        a.mov(3, 0);
        if seeds_at != 0 {
            a.seeds(-767, 1, one, 1); // one signer, with one seed: the array of its seeds is at -767
            a.movr(7, 10);
            a.add(7, -767);
            a.stxdw(10, seeds_at, 7);
            a.stdw(10, seeds_at + 8, 1);
            a.movr(4, 10);
            a.add(4, seeds_at as i32);
            a.mov(5, 1);
        } else {
            a.mov(4, 0);
            a.mov(5, 0);
        }
        a.call("sol_invoke_signed_c");
        a.log_reg(0);
        a.exit();
    }
    // programs a program may or may not call: the loaders (the upgradeable one only for some of its
    // instructions) and the precompiles may not; the fourth loader may
    let deprecated_loader = a.ro(&base58("BPFLoader1111111111111111111111111111111111"));
    let native_loader = a.ro(&base58("NativeLoader1111111111111111111111111111111"));
    let ed25519 = a.ro(&base58("Ed25519SigVerify111111111111111111111111111"));
    let secp256k1 = a.ro(&base58("KeccakSecp256k11111111111111111111111111111"));
    let secp256r1 = a.ro(&base58("Secp256r1SigVerify1111111111111111111111111"));
    let fourth_loader = a.ro(&base58("LoaderV411111111111111111111111111111111111"));
    let close = a.ro(&[5, 0, 0, 0]);
    let set_authority_checked = a.ro(&[7, 0, 0, 0]);
    let extend_checked = a.ro(&[9, 0, 0, 0, 0, 0, 0, 0]);
    for (callee, data, len) in [(deprecated_loader, write, 16), (native_loader, write, 16), (upgradeable, close, 4),
        (upgradeable, set_authority_checked, 4), (upgradeable, extend_checked, 8), (upgradeable, write, 0),
        (ed25519, write, 16), (secp256k1, write, 16), (secp256r1, write, 16), (fourth_loader, write, 16)]
    {
        next(&mut a);
        a.addr(7, callee);
        a.stxdw(10, -256, 7);
        a.stdw(10, -248, 0);
        a.stdw(10, -240, 0);
        a.addr(7, data);
        a.stxdw(10, -232, 7);
        a.stdw(10, -224, len);
        a.movr(1, 10);
        a.add(1, -256);
        for k in 2..6 {
            a.mov(k, 0);
        }
        a.call("sol_invoke_signed_c");
        a.log_reg(0);
        a.exit();
    }
    // faults of the machine itself, which cost a program all it has left (the verifier refuses the
    // ones it can see: an unknown instruction, a division by the constant 0, a jump out of the code)
    next(&mut a); // a division by a register that holds 0
    a.mov(6, 0);
    a.mov(7, 1);
    a.put(insn(0x3f, 7, 6, 0, 0));
    a.log(b"after");
    a.exit();
    next(&mut a); // callx to address 0
    a.mov(7, 0);
    a.put(insn(0x8d, 0, 0, 0, 7));
    a.log(b"after");
    a.exit();
    next(&mut a); // callx to itself, without end
    let here = a.code.len();
    a.addr(7, Place::Code(here));
    a.put(insn(0x8d, 0, 0, 0, 7));
    a.log(b"after");
    a.exit();
    next(&mut a); // a system call by a name the runtime does not know
    a.call("sol_no_such_call");
    a.log(b"after");
    a.exit();
    // calls to the system program with alice's account view: Agave checks that each view names the
    // account's own key, owner, balance and data where it laid them out in the input
    // (these are modes FIRST_WITH_ACCOUNT and on)
    let (key, owner, balance, data) = (INPUT + 16, INPUT + 80 - 32, INPUT + 80, INPUT + 96);
    let view = |key: u64, balance: u64, len: u64, data: u64, owner: u64| {
        let mut v = vec![];
        for w in [key, balance, len, data, owner, 0, 0x100] {
            v.extend_from_slice(&w.to_le_bytes());
        }
        v
    };
    let ro_view = a.ro(&view(key, balance, 0, data, owner));
    // a C instruction at r10 - 256 for the system program, with alice writable (a SolAccountMeta at
    // r10 - 320) and no data; the views at `views`, `count` of them
    let c_call = |a: &mut Asm, views: Option<Place>, views_at: u64| {
        a.put_place(-256, system);
        a.put_stack(-248, -320);
        a.put64(-240, 1);
        a.put_place(-232, system);
        a.put64(-224, 0);
        a.put64(-320, key);
        a.put64(-312, 1); // writable, not a signer
        a.movr(1, 10);
        a.add(1, -256);
        match views {
            Some(p) => a.addr(2, p),
            None if views_at != 0 => {
                // in the instruction's data, 8 bytes in
                a.movr(2, 9);
                a.add(2, 8);
            }
            None => {
                a.movr(2, 10);
                a.add(2, -512);
            }
        }
        a.mov(3, 1);
        a.mov(4, 0);
        a.mov(5, 0);
        a.call("sol_invoke_signed_c");
        a.log_reg(0);
        a.exit();
    };
    // a C view at r10 - 512, one of its addresses (or its length) changed
    for change in 0..6 {
        next(&mut a);
        let mut fields = [key, balance, 0, data, owner];
        match change {
            1 => {
                a.copy(key, -600, 4);
                fields[0] = 0;
            }
            2 => {
                a.copy(owner, -600, 4);
                fields[4] = 0;
            }
            3 => {
                a.copy(balance, -600, 1);
                fields[1] = 0;
            }
            4 => fields[3] = 0,
            5 => fields[2] = 10241,
            _ => {}
        }
        for (k, f) in fields.iter().enumerate() {
            let at = -512 + 8 * k as i16;
            if *f == 0 && k != 2 {
                a.put_stack(at, -600);
            } else {
                a.put64(at, *f);
            }
        }
        a.put64(-472, 0);
        a.put64(-464, 0x100);
        c_call(&mut a, None, 0);
    }
    next(&mut a); // the views in read-only memory: where the length is kept cannot be written
    c_call(&mut a, Some(ro_view), 0);
    next(&mut a); // the views in the instruction's data, which is in the input
    c_call(&mut a, None, 1);
    // Rust: a StableInstruction at r10 - 256 (accounts, data, program id), alice's AccountMeta at r10 - 360,
    // AccountInfos at r10 - 512, the balance's Rc box at r10 - 600, the data's at r10 - 640
    for case in 0..3 {
        next(&mut a);
        a.put_stack(-256, -360);
        a.put64(-248, 1);
        a.put64(-240, 1);
        a.put_place(-232, system);
        a.put64(-224, 0);
        a.put64(-216, 0);
        for k in 0..4 {
            a.put64(-208 + 8 * k, 0); // the system program's address: zeros
        }
        a.copy(key, -360, 4);
        a.put64(-328, 0x100); // not a signer, writable
        a.put64(-512, key);
        a.put_stack(-504, -600);
        a.put_stack(-496, -640);
        a.put64(-488, owner);
        a.put64(-480, 0);
        a.put64(-472, 0x100);
        a.put64(-576, balance); // the balance cell: the address of the balance
        if case == 2 {
            a.put_stack(-616, -700); // the data cell: the address of the data, here a copy
        } else {
            a.put64(-616, data);
        }
        a.put64(-608, 0); // and its length
        if case == 1 {
            // a second view, of the probe's own address, its cells at address 0
            a.put_place(-464, program_id);
            a.put64(-456, 0);
            a.put64(-448, 0);
            a.put_place(-440, program_id);
            a.put64(-432, 0);
            a.put64(-424, 0);
        }
        a.movr(1, 10);
        a.add(1, -256);
        a.movr(2, 10);
        a.add(2, -512);
        a.mov(3, if case == 1 { 2 } else { 1 });
        a.mov(4, 0);
        a.mov(5, 0);
        a.call("sol_invoke_signed_rust");
        a.log_reg(0);
        a.exit();
    }
    next(&mut a); // calls itself, with mode 0: its address is in the transaction, but not among its accounts
    a.movr(7, 9);
    a.add(7, 1); // the program's address follows the instruction's one byte of data
    a.stxdw(10, -256, 7);
    a.put64(-248, 0);
    a.put64(-240, 0);
    a.put_place(-232, system); // one zero byte
    a.put64(-224, 1);
    a.movr(1, 10);
    a.add(1, -256);
    for k in 2..6 {
        a.mov(k, 0);
    }
    a.call("sol_invoke_signed_c");
    a.log_reg(0);
    a.exit();
    // the instruction before this one (the test sends one), its header (two u64s: the data's length, then
    // the number of accounts) at r10 - 255, not aligned, then at r10 - 256; the program id, the data and the
    // accounts below it. The header starts as zeros, which are not the sizes, so a call writes the sizes there.
    for at in [-255i32, -256] {
        next(&mut a);
        a.mov(1, 0);
        a.movr(2, 10);
        a.add(2, at);
        a.movr(3, 10);
        a.add(3, -320);
        a.movr(4, 10);
        a.add(4, -352);
        a.movr(5, 10);
        a.add(5, -512);
        a.call("sol_get_processed_sibling_instruction");
        a.log_reg(0);
        a.ldxdw(6, 10, at as i16);
        a.log_reg(6);
        a.exit();
    }
    assert_eq!(m, MODES.len());

    // jumps
    for (pc, to) in &a.jumps {
        let target = a.labels[to] as i64;
        let off = target - (*pc as i64 + 1);
        let w = a.code[*pc];
        a.code[*pc] = (w & !(0xffff << 16)) | ((off as i16 as u16 as u64) << 16);
    }

    // the dynamic symbols: one for each system call named, undefined, so the loader resolves it
    let mut names: Vec<&str> = a.calls.iter().map(|c| c.1).collect();
    names.sort();
    names.dedup();
    let mut dynstr = vec![0u8];
    let mut dynsym = vec![0u8; 24];
    let mut sym_of = BTreeMap::new();
    for (i, n) in names.iter().enumerate() {
        let name_off = dynstr.len() as u32;
        dynstr.extend_from_slice(n.as_bytes());
        dynstr.push(0);
        dynsym.extend_from_slice(&name_off.to_le_bytes());
        dynsym.push(0x10); // global, no type
        dynsym.push(0);
        dynsym.extend_from_slice(&0u16.to_le_bytes());
        dynsym.extend_from_slice(&0u64.to_le_bytes());
        dynsym.extend_from_slice(&0u64.to_le_bytes());
        sym_of.insert(*n, i as u64 + 1);
    }

    // the layout: header, program headers, then each section at an offset that is also its address
    let align = |x: usize| (x + 7) & !7;
    let phnum = 3;
    let text_off = align(64 + 56 * phnum);
    let text_len = 8 * a.code.len();
    let dynsym_off = align(text_off + text_len);
    let dynstr_off = dynsym_off + dynsym.len();
    let rodata_off = align(dynstr_off + dynstr.len());
    let rodata_end = rodata_off + a.rodata.len();
    let dynamic_off = align(rodata_end);
    let rel_off = dynamic_off + 16 * 8;
    let rel_len = 16 * a.calls.len();
    let shstrtab_off = rel_off + rel_len;
    let shnames: [&str; 8] = ["", ".text", ".dynsym", ".dynstr", ".rodata", ".dynamic", ".rel.dyn", ".shstrtab"];
    let mut shstrtab = vec![];
    let mut shname = vec![];
    for n in shnames {
        shname.push(shstrtab.len() as u32);
        shstrtab.extend_from_slice(n.as_bytes());
        shstrtab.push(0);
    }
    let shoff = align(shstrtab_off + shstrtab.len());

    for (pc, place) in a.addrs.clone() {
        let v = RO + match place {
            Place::Rodata(o) => (rodata_off + o) as u64,
            Place::Dynstr(o) => (dynstr_off + o) as u64,
            Place::RodataEnd => rodata_end as u64,
            Place::Code(pc) => (text_off + 8 * pc) as u64,
        };
        a.code[pc] = insn(0x18, (a.code[pc] >> 8 & 15) as u8, 0, 0, v as u32 as i32);
        a.code[pc + 1] = insn(0, 0, 0, 0, (v >> 32) as u32 as i32);
    }

    let mut f = vec![];
    let u16le = |f: &mut Vec<u8>, v: u16| f.extend_from_slice(&v.to_le_bytes());
    let u32le = |f: &mut Vec<u8>, v: u32| f.extend_from_slice(&v.to_le_bytes());
    let u64le = |f: &mut Vec<u8>, v: u64| f.extend_from_slice(&v.to_le_bytes());
    f.extend_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    u16le(&mut f, 3); // a shared object
    u16le(&mut f, 247); // BPF
    u32le(&mut f, 1);
    u64le(&mut f, text_off as u64); // the entry point: the first instruction
    u64le(&mut f, 64);
    u64le(&mut f, shoff as u64);
    u32le(&mut f, 0); // sBPF v0
    u16le(&mut f, 64);
    u16le(&mut f, 56);
    u16le(&mut f, phnum as u16);
    u16le(&mut f, 64);
    u16le(&mut f, shnames.len() as u16);
    u16le(&mut f, shnames.len() as u16 - 1);
    let phdr = |f: &mut Vec<u8>, kind: u32, flags: u32, off: usize, len: usize| {
        f.extend_from_slice(&kind.to_le_bytes());
        f.extend_from_slice(&flags.to_le_bytes());
        for v in [off as u64, off as u64, off as u64, len as u64, len as u64, 8] {
            f.extend_from_slice(&v.to_le_bytes());
        }
    };
    phdr(&mut f, 1, 5, text_off, text_len); // the code
    phdr(&mut f, 1, 4, dynsym_off, shstrtab_off - dynsym_off); // everything else the loader reads
    phdr(&mut f, 2, 6, dynamic_off, 16 * 8);
    let pad = |f: &mut Vec<u8>, to: usize| f.resize(to, 0);
    pad(&mut f, text_off);
    for w in &a.code {
        u64le(&mut f, *w);
    }
    pad(&mut f, dynsym_off);
    f.extend_from_slice(&dynsym);
    f.extend_from_slice(&dynstr);
    pad(&mut f, rodata_off);
    f.extend_from_slice(&a.rodata);
    pad(&mut f, dynamic_off);
    for (tag, val) in [(17, rel_off), (18, rel_len), (19, 16), (6, dynsym_off), (5, dynstr_off), (10, dynstr.len()), (11, 24), (0, 0)] {
        u64le(&mut f, tag);
        u64le(&mut f, val as u64);
    }
    pad(&mut f, rel_off);
    for (pc, name) in &a.calls {
        u64le(&mut f, (text_off + 8 * pc) as u64);
        u64le(&mut f, sym_of[name] << 32 | 10); // R_BPF_64_32: a call by name
    }
    f.extend_from_slice(&shstrtab);
    pad(&mut f, shoff);
    // name, type, flags, address, offset, size, link, info, alignment, entry size
    let sections: [(u32, u64, u64, usize, usize, u32, u32, u64); 8] = [
        (0, 0, 0, 0, 0, 0, 0, 0),
        (1, 6, 1, text_off, text_len, 0, 0, 0),
        (11, 2, 1, dynsym_off, dynsym.len(), 3, 1, 24),
        (3, 2, 1, dynstr_off, dynstr.len(), 0, 0, 0),
        (1, 2, 1, rodata_off, a.rodata.len(), 0, 0, 0),
        (6, 3, 1, dynamic_off, 16 * 8, 3, 0, 16),
        (9, 2, 1, rel_off, rel_len, 2, 0, 16),
        (3, 0, 0, shstrtab_off, shstrtab.len(), 0, 0, 0),
    ];
    for (i, (kind, flags, alloc, off, len, link, info, entsize)) in sections.iter().enumerate() {
        u32le(&mut f, shname[i]);
        u32le(&mut f, *kind);
        u64le(&mut f, *flags);
        u64le(&mut f, if *alloc == 1 { *off as u64 } else { 0 });
        u64le(&mut f, *off as u64);
        u64le(&mut f, *len as u64);
        u32le(&mut f, *link);
        u32le(&mut f, *info);
        u64le(&mut f, if i == 0 { 0 } else { 8 });
        u64le(&mut f, *entsize);
    }
    std::fs::write(&out, &f).unwrap();
    eprintln!("{out}: {} bytes, {} instructions, {} system calls by name", f.len(), a.code.len(), a.calls.len());
}
