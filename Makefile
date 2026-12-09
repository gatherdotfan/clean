# lean-solana-client build.
#
# No C toolchain is involved: the compiler is the prebuilt bootstrap/leanc
# (a 240 KB static binary), and everything after that is leanc turning Lean
# into machine code. `make from-c` rebuilds the compiler from its C source
# for those who want to; `make verify-seed` checks that both compilers emit
# the same bytes.

CC      ?= cc
CFLAGS  ?= -O2 -Wall -Wextra -Wno-unused-parameter -Wno-missing-field-initializers
LEANC   := build/leanc
SEED    := bootstrap/leanc
SRC     := $(wildcard leanc/*.c) leanc/leanc.h
LEAN_SRC := $(wildcard rt/*.lean lib/*.lean lib/*/*.lean client/*.lean)
INCLUDE := -I rt -I lib -I client
# No code may be able to fail at run time: the build stops unless every check is proven away, and every
# array index by a proof that Lean's kernel checks (lake build, the CI job "official Lean agrees").
PROVEN  := --proven "" --kernel ""
# Extra leanc options for the client, e.g. `make LEANC_FLAGS=--regalloc` (the register-allocating backend).
LEANC_FLAGS ?=

all: $(LEANC) build/leansol

# The compiler: by default, the checked-in seed.
$(LEANC): $(SEED)
	@mkdir -p build
	cp $(SEED) $@

# The client: Lean in, static x86-64 ELF out.
build/leansol: $(LEANC) $(LEAN_SRC)
	$(LEANC) -v --whole $(LEANC_FLAGS) $(PROVEN) $(INCLUDE) -o $@ client/Main.lean

run: build/leansol
	./build/leansol

test: $(LEANC)
	tests/run.sh
	tests/leanc_checks.sh

# Incremental snapshots applied to a store, on archives Agave wrote (needs the client): with the archive
# unpacked in a process of its own, then in the one that reads the tar.
snapshot-test: build/leansol
	tests/snapshot_incremental.sh
	tests/snapshot_incremental.sh --one-process

# ---- optional: the compiler from its C source ------------------------------

# No libc, no dynamic linker: leanc itself is a static, freestanding binary.
build/leanc-c: $(SRC)
	@mkdir -p build
	$(CC) -std=gnu11 $(CFLAGS) -ffreestanding -fno-stack-protector -fno-builtin -nostdlib -static \
		-o $@ leanc/*.c

# Use the compiler built from C instead of the seed.
from-c: build/leanc-c
	cp build/leanc-c $(LEANC)

# The seed's machine code depends on which C compiler built it; what must not
# depend on anything is its output. Compile the client with the seed and with
# a compiler built here from C, and require identical bytes.
verify-seed: build/leanc-c
	build/leanc-c $(INCLUDE) -o build/leansol.from-c client/Main.lean
	$(SEED) $(INCLUDE) -o build/leansol.from-seed client/Main.lean
	cmp build/leansol.from-c build/leansol.from-seed
	@echo "seed and source agree: identical client binary ($$(sha256sum < build/leansol.from-seed | cut -c1-16)...)"

# After changing leanc/*.c: refresh the seed.
update-seed: build/leanc-c
	cp build/leanc-c $(SEED)

# The machine code of Fast.mulMont6, addMod6 and subMod6 in leanc/gen.c must be what its source makes:
# leanc/code/field6.py's assembly, put together by clang ($(CC) must be clang, which reads its Intel syntax),
# read out by leanc/code/blob.py.
check-field6:
	@mkdir -p build
	python3 leanc/code/field6.py > build/field6.s
	$(CC) -target x86_64-linux-gnu -c build/field6.s -o build/field6.o
	python3 leanc/code/blob.py build/field6.o mul_mont6 add_mod6 sub_mod6 > build/field6.made
	sed -n '/^static const u8 code_mul_mont6/,/};$$/p; /^static const u8 code_add_mod6/,/};$$/p; /^static const u8 code_sub_mod6/,/};$$/p' leanc/gen.c > build/field6.gen
	cmp build/field6.made build/field6.gen
	@echo "field6: gen.c's routines are what leanc/code/field6.py makes"

# The same for Ed25519's field arithmetic (Ed25519.Fe.Machine): leanc/code/fe25519.py's assembly.
check-fe25519:
	@mkdir -p build
	python3 leanc/code/fe25519.py > build/fe25519.s
	$(CC) -target x86_64-linux-gnu -c build/fe25519.s -o build/fe25519.o
	python3 leanc/code/blob.py build/fe25519.o fe_mul fe_sq fe_add fe_sub > build/fe25519.made
	sed -n '/^static const u8 code_fe_mul/,/};$$/p; /^static const u8 code_fe_sq/,/};$$/p; /^static const u8 code_fe_add/,/};$$/p; /^static const u8 code_fe_sub/,/};$$/p' leanc/gen.c > build/fe25519.gen
	cmp build/fe25519.made build/fe25519.gen
	@echo "fe25519: gen.c's routines are what leanc/code/fe25519.py makes"

# The same for Ed25519's point operations (Ed25519.Proj.Machine.dbl and the others): leanc/code/ed25519_points.py.
check-points:
	@mkdir -p build
	python3 leanc/code/ed25519_points.py > build/points.s
	$(CC) -target x86_64-linux-gnu -c build/points.s -o build/points.o
	python3 leanc/code/blob.py build/points.o pt_dbl pt_to_proj pt_to_point pt_add_cached pt_sub_cached > build/points.made
	sed -n '/^static const u8 code_pt_/,/};$$/p' leanc/gen.c > build/points.gen
	cmp build/points.made build/points.gen
	@echo "points: gen.c's routines are what leanc/code/ed25519_points.py makes"

# libzstd's decoder as machine code (lib/Encoding/ZstdCode.lean), made from leanc/code/zstd/ by leanc/code/zstd.py
# with the clang and ld.lld of the Lean toolchain that lean-toolchain names: one pinned compiler, so the bytes
# are the same wherever they are made. `make zstd-code` writes the file; `make check-zstd-code` (CI) requires
# it to be what the source makes.
ZSTD_TOOLS ?= $(shell lean --print-prefix 2>/dev/null)/bin

zstd-code:
	python3 leanc/code/zstd.py $(ZSTD_TOOLS) lib/Encoding/ZstdCode.lean build/zstd

check-zstd-code:
	python3 leanc/code/zstd.py $(ZSTD_TOOLS) build/ZstdCode.lean build/zstd
	cmp build/ZstdCode.lean lib/Encoding/ZstdCode.lean
	@echo "zstd: lib/Encoding/ZstdCode.lean is what leanc/code/zstd/ makes"

# BLAKE3's AVX-512 code as machine code (lib/Crypto/Blake3Code.lean, for `--blake3 native`), made from
# leanc/code/blake3/ by leanc/code/blake3.py with the clang and ld.lld of the Lean toolchain that lean-toolchain
# names: one pinned compiler, so the bytes are the same wherever they are made. `make blake3-code` writes the
# file; `make check-blake3-code` (CI) requires it to be what the source makes.
BLAKE3_TOOLS ?= $(shell lean --print-prefix 2>/dev/null)/bin

blake3-code:
	python3 leanc/code/blake3.py $(BLAKE3_TOOLS) lib/Crypto/Blake3Code.lean build/blake3

check-blake3-code:
	python3 leanc/code/blake3.py $(BLAKE3_TOOLS) build/Blake3Code.lean build/blake3
	cmp build/Blake3Code.lean lib/Crypto/Blake3Code.lean
	@echo "blake3: lib/Crypto/Blake3Code.lean is what leanc/code/blake3/ makes"

# Hosted build with sanitizers, for working on the compiler itself.
build/leanc-debug: $(SRC)
	@mkdir -p build
	$(CC) -std=gnu11 -g -O0 -Wall -Wextra -Wno-unused-parameter -DLEANC_HOSTED -fsanitize=address,undefined \
		-fno-builtin -o $@ leanc/*.c

# ---- optional: on-chain programs --------------------------------------------
#
# tests/programs/ holds sBPF programs used as test inputs: programs written
# in Lean and compiled by toly's lean-svm (https://github.com/aeyakovenko/lean-svm,
# Apache-2.0), and two builds of the SPL token programs. This rebuilds the
# lean-svm ones from that repository at a pinned commit, compares them with
# the checked-in files, and checks every file's hash. Needs git and `lake`.
LEAN_SVM := https://github.com/aeyakovenko/lean-svm
LEAN_SVM_COMMIT := 81507bb6f8309b4f20be5dd4ee326ed030079c68

programs:
	@mkdir -p build/programs
	@test -d build/lean-svm || git clone -q $(LEAN_SVM) build/lean-svm
	cd build/lean-svm && git fetch -q && git checkout -q $(LEAN_SVM_COMMIT) && lake build LeanSVM Examples lean-svm
	@for pair in Noop:noop Counter:counter Vault:vault HashCheck:hashcheck Amm:amm \
			BondingCurve:bonding_curve DutchAuction:dutch_auction; do \
		p=$${pair%%:*}; out=$${pair##*:}.so; \
		(cd build/lean-svm && lake exe lean-svm build Examples.$$p Examples.$$p.entrypoint -o ../programs/$$out > /dev/null) && \
		cmp build/programs/$$out tests/programs/$$out && echo "$$out: identical to tests/programs/$$out" || exit 1; \
	done
	cd tests/programs && sha256sum -c SHA256SUMS

# Several tests are checked against Agave itself. tests/oracle is a Rust
# program that runs the same scenarios on Agave's own program runtime
# (through LiteSVM) and prints the same report; the two must agree exactly:
# signatures, results, fees, compute units, logs, addresses, balances.
# It is built twice from one source: against Agave 3.1 (tests/oracle) and
# against Agave 4.3 (tests/oracle-next), which also runs sBPF v3 and checks
# the BLS12-381 signatures and the ZK ElGamal proofs against the libraries
# the validators use.
# Needs a Rust toolchain; not part of `make test`.
P = tests/programs
oracle:
	cargo build --release --quiet --manifest-path tests/oracle/Cargo.toml --target-dir build/oracle
	cargo build --release --quiet --manifest-path tests/oracle-next/Cargo.toml --target-dir build/oracle-next
	awk '/^--- not yet checked against Agave/ {exit} {print}' tests/expected/transaction.txt > build/oracle/transaction-agave.txt
	build/oracle/release/oracle transaction $(P)/sysvar_probe.so $(P)/counter.so | diff - build/oracle/transaction-agave.txt
	awk '/^--- not yet checked against Agave/ {exit} {print}' tests/expected/builtins.txt > build/oracle-next/builtins-agave.txt
	build/oracle-next/release/oracle-next builtins $(P)/counter.so $(P)/noop.so | diff - build/oracle-next/builtins-agave.txt
	build/oracle-next/release/oracle-next anchor $(P)/anchor_vault.so $(P)/anchor_vault_v3.so | diff - tests/expected/anchor.txt
	build/oracle-next/release/oracle-next versions $(P)/sysvar_probe.so $(P)/sysvar_probe_v1.so $(P)/sysvar_probe_v2.so $(P)/sysvar_probe_v3.so | diff - tests/expected/versions.txt
	build/oracle-next/release/oracle-next verifier $(P)/counter.so $(P)/sysvar_probe_v1.so $(P)/sysvar_probe_v2.so $(P)/sysvar_probe_v3.so | diff - tests/expected/verifier.txt
	build/oracle-next/release/oracle-next bls | diff - tests/expected/bls.txt
	build/oracle-next/release/oracle-next memory $(P)/memory_probe.so | diff - tests/expected/memory.txt
	build/oracle-next/release/oracle-next vote | diff - tests/expected/vote.txt
	build/oracle-next/release/oracle-next zkproof tests/zkproofs.bin | diff - tests/expected/zkproof.txt
	build/oracle-next/release/oracle-next syscalls $(P)/syscall_probe.so | diff - tests/expected/syscalls.txt
	@echo "Agave's runtime and the Lean virtual machine agree on every scenario"

# `Voter` against Agave's votor on the same events. tests/votor-diff is a harness that plays scenarios
# (hand-written ones, and random ones from seeds) to Agave's own votor 4.3.2 from crates.io: its event
# handler, consensus pool, stake counters and timers, in virtual time (tests/votor-diff/harness.rs says
# how they are joined). It writes what it told Agave and the votes Agave cast, step by step; the
# Lean side (tests/votor_diff.lean) tells `Voter` the same and compares. `make test` runs it on the trace
# kept in tests/votor/agave.txt; this target makes that trace again from Agave (it must come out the
# same), then plays VOTOR_DIFF_COUNT more random scenarios of 100 events each. Needs a Rust toolchain;
# builds Agave's votor with its dependencies (rocksdb among them, from Anza's fork as Agave builds it).
VOTOR_DIFF_COUNT ?= 5000
VD := build/votor-diff
votor-diff: $(LEANC)
	sh tests/votor-diff/patch.sh
	cargo build --release --quiet --manifest-path tests/votor-diff/Cargo.toml --target-dir $(VD)/target
	$(VD)/target/release/votor-diff fixture > $(VD)/fixture.txt
	cmp $(VD)/fixture.txt tests/votor/agave.txt
	$(VD)/target/release/votor-diff random 100001 $(VOTOR_DIFF_COUNT) 100 --counts > $(VD)/trace.txt
	@echo "expect $(VOTOR_DIFF_COUNT)" >> $(VD)/trace.txt
	sed 's|"tests/votor/agave.txt"|"$(VD)/trace.txt"|' tests/votor_diff.lean > $(VD)/votor_diff_all.lean
	$(LEANC) --proven Voter. -I rt -I lib -o $(VD)/votor_diff_all $(VD)/votor_diff_all.lean
	$(VD)/votor_diff_all > $(VD)/report.txt || { cat $(VD)/report.txt; exit 1; }
	@cat $(VD)/report.txt
	@grep -q '^scenarios that differ: 0$$' $(VD)/report.txt && echo "Agave's votor and Voter cast the same votes on every scenario"

# Optional: the execution model against the fixtures Agave and Firedancer share
# (github.com/firedancer-io/test-vectors, instr/fixtures; see conformance/Conformance.lean).
#   make conformance VECTORS=path/to/test-vectors FEATURES=list-of-every-feature-agave-knows
build/conformance: $(LEANC) $(LEAN_SRC) conformance/Conformance.lean
	$(LEANC) -v --whole $(PROVEN) $(INCLUDE) -o $@ conformance/Conformance.lean

# A program's input before and after it runs in the model: half of comparing a compiled program with its Lean
# source (lean-amm's scripts/refine.sh runs the other half)
build/image: $(LEANC) $(LEAN_SRC) conformance/Image.lean
	$(LEANC) -v --whole $(PROVEN) $(INCLUDE) -o $@ conformance/Image.lean

conformance: build/conformance
	find "$(VECTORS)/instr/fixtures" -name '*.fix' > build/conformance-list.txt
	sort -o build/conformance-list.txt build/conformance-list.txt
	build/conformance build/conformance-list.txt $(FEATURES)

# Optional: have the official Lean toolchain type-check every Lean file here
# and re-run the tests under it. Needs `lake` (https://lean-lang.org).
lean-check: $(LEANC) lean-gaps proofs
	tests/run.sh --oracle

# The theorems the README names, checked by Lean's kernel, and what each rests on (proofs/axioms.lean):
# Lean's three standard axioms and nothing else.
STANDARD := (propext|Classical\.choice|Quot\.sound)
proofs:
	@mkdir -p build
	@lake build Proofs > build/proofs.log 2>&1 || { cat build/proofs.log; exit 1; }
	@lake env lean proofs/axioms.lean > build/axioms.txt 2>&1 || { cat build/axioms.txt; exit 1; }
	@cat build/axioms.txt
	@if grep -vE "^'[^']+' (depends on axioms: \[$(STANDARD)(, $(STANDARD))*\]|does not depend on any axioms)$$" build/axioms.txt; then \
		echo "proofs: a theorem rests on more than Lean's standard axioms"; exit 1; fi
	@echo "proofs: $$(wc -l < build/axioms.txt | tr -d ' ') theorems, each on Lean's standard axioms only"

# Every proof must be whole, and lake build only warns of one that is not: no `sorry` (nor a tactic that
# stands for one, like `admit`, which Lean reports the same way), no `axiom` of this repository's own, and
# no `native_decide` (which takes the compiler's word for a proof). Without --wfail, which would also stop
# on unused variables and deprecated names.
lean-gaps:
	@mkdir -p build
	@if grep -rnwE 'sorry|native_decide' --include='*.lean' rt lib client proofs tests; then \
		echo "lean-gaps: sorry or native_decide in the source"; exit 1; fi
	@if grep -rnE '^[[:space:]]*((private|protected|noncomputable|unsafe|partial)[[:space:]]+)*axiom[[:space:]]' \
		--include='*.lean' rt lib client proofs tests; then echo "lean-gaps: an axiom in the source"; exit 1; fi
	@lake build > build/lake.log 2>&1; s=$$?; cat build/lake.log; [ $$s -eq 0 ]
	@if grep -nE "declaration uses .sorry." build/lake.log; then echo "lean-gaps: a declaration uses sorry"; exit 1; fi
	@echo "lean-gaps: no sorry, no axiom, no native_decide"

clean:
	rm -rf build

.PHONY: all run test snapshot-test from-c verify-seed update-seed check-field6 zstd-code check-zstd-code check-fe25519 check-points check-blake3-code blake3-code programs oracle votor-diff conformance lean-check lean-gaps proofs clean
