#!/usr/bin/env python3
"""Random programs for leanc's register-allocating backend: each is compiled with and without --regalloc and
run both ways, and the two runs must print the same lines and exit the same way.

  tests/regalloc_fuzz.py [--seed N] [--programs N] [--functions N] [--leanc PATH] [--run PREFIX] [--keep DIR]

A program is a chain of functions over UInt8, UInt32, UInt64, Nat and Bool: arithmetic, shifts, comparisons,
conversions, if, match on numbers, let, mutable variables, for and while loops with break and early return,
and calls to the functions before it. main prints every function's result on a few inputs. A program whose
gen.c build fails to compile is the generator's fault and is counted apart; one whose two builds disagree is
kept in --keep (default build/regalloc-fuzz) with its seed.

The shapes grow with what the backend covers (the scalar subset for now)."""
import argparse
import os
import random
import subprocess
import sys

TYPES = ["UInt64", "UInt32", "UInt8", "Nat", "Bool"]
NUM = ["UInt64", "UInt32", "UInt8", "Nat"]
# --pointers: heap values too (reference counts, in-place updates, moves, matches on constructors)
PTRS = ["Array UInt64", "ByteArray", "S", "Option UInt64", "String"]
PRELUDE = """import Fast

structure S where
  a : UInt64
  b : Array UInt64
  c : Nat

def digA (x : Array UInt64) : UInt64 := Id.run do
  let mut h : UInt64 := 7
  for i in [0:x.size] do
    h := h * 31 + x[i]!
  return h

def digB (x : ByteArray) : UInt64 := Id.run do
  let mut h : UInt64 := 5
  for i in [0:x.size] do
    h := h * 33 + x[i]!.toUInt64
  return h

-- 32 bytes (an address's size) from x, but byte k % 32 is v: equal keys, and keys that differ in any one word
def key32 (x : UInt64) (k : Nat) (v : UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for i in [0:32] do
    b := b.push (if i == k % 32 then v else (x >>> (8 * (i % 8)).toUInt64).toUInt8)
  return b

def digS (s : S) : UInt64 := s.a * 3 + digA s.b * 7 + s.c.toUInt64

def digO (o : Option UInt64) : UInt64 := match o with
  | some x => x + 1
  | none => 0

"""
DIGEST = {"Array UInt64": "digA", "ByteArray": "digB", "S": "digS", "Option UInt64": "digO"}
BITS = {"UInt64": 64, "UInt32": 32, "UInt8": 8}


def lit(r, t):
    if t == "Bool":
        return r.choice(["true", "false"])
    if t == "Nat":
        return str(r.choice([0, 1, 2, 3, 7, 10, 64, 255, 1000, r.randrange(0, 100000)]))
    b = BITS[t]
    v = r.choice([0, 1, 2, 3, 31, 32, 63, 64, (1 << b) - 1, (1 << (b - 1)), r.randrange(0, 1 << b), r.randrange(0, 256)])
    return f"({v % (1 << b)} : {t})"


class Gen:
    def __init__(self, r, pointers=False):
        self.r = r
        self.funcs = []  # (name, param types, result type)
        self.types = TYPES + (PTRS if pointers else [])

    def var(self, env, t):
        c = [n for n, ty in env if ty == t]
        return self.r.choice(c) if c else None

    def conv(self, e, src, dst):
        if src == dst:
            return e
        if src in PTRS:
            e = f"({DIGEST[src]} {e})" if src in DIGEST else f"({e}).length.toUInt64"
            src = "UInt64"
            if src == dst:
                return e
        if src == "Bool":
            return f"(if {e} then {lit(self.r, dst) if dst != 'Bool' else 'true'} else {lit(self.r, dst) if dst != 'Bool' else 'false'})"
        if dst == "Bool":
            return f"({e} == {lit(self.r, src)})"
        if dst == "Nat":
            return f"({e}).toNat"
        if src == "Nat":
            return f"({e}).to{dst}"
        return f"({e}).to{dst}"

    def ptr_expr(self, env, t, d):
        r = self.r
        v = self.var(env, t)
        if d <= 0 or (v and r.random() < 0.35):
            if v:
                return v
            return {"Array UInt64": "(#[] : Array UInt64)", "ByteArray": "ByteArray.empty", "S": "({ a := 1, b := #[], c := 2 } : S)",
                    "Option UInt64": "(none : Option UInt64)", "String": '""'}[t]
        k = r.random()
        if k < 0.12:
            c = [f for f in self.funcs if f[2] == t]
            if c:
                name, ps, res = r.choice(c)
                return f"({name} " + " ".join(f"({self.expr(env, p, d - 2)})" for p in ps) + ")"
        k = r.random()
        if t == "Array UInt64":
            a = self.ptr_expr(env, t, d - 1)
            if k < 0.2:
                return f"#[{self.expr(env, 'UInt64', d - 1)}, {self.expr(env, 'UInt64', d - 1)}]"
            if k < 0.45:
                return f"({a}.push {self.expr(env, 'UInt64', d - 1)})"
            if k < 0.65:
                return f"({a}.set! ({self.expr(env, 'Nat', d - 1)} % 4) {self.expr(env, 'UInt64', d - 1)})"
            if k < 0.75:
                return f"({a}.pop)"
            if k < 0.8:
                return f"(Array.replicate ({self.expr(env, 'Nat', d - 1)} % 5) {self.expr(env, 'UInt64', d - 1)})"
            if k < 0.85:  # (zeros: inline with --regalloc-inline-rt)
                return f"(Array.replicate ({self.expr(env, 'Nat', d - 1)} % 7) (0 : UInt64))"
            return f"({self.ptr_expr(env, 'S', d - 1)}).b"
        if t == "ByteArray":
            a = self.ptr_expr(env, t, d - 1)
            if k < 0.45:
                return f"({a}.push {self.expr(env, 'UInt8', d - 1)})"
            if k < 0.65:  # (Rt.baPush16/32/64: inline with --regalloc-inline-rt)
                return f"(Fast.push{r.choice([16, 32, 64])} {a} {self.expr(env, 'UInt64', d - 1)})"
            return f"({a}.set! ({self.expr(env, 'Nat', d - 1)} % 3) {self.expr(env, 'UInt8', d - 1)})"
        if t == "S":
            if k < 0.5:
                return (f"({{ a := {self.expr(env, 'UInt64', d - 1)}, b := {self.ptr_expr(env, 'Array UInt64', d - 1)}, "
                        f"c := {self.expr(env, 'Nat', d - 1)} }} : S)")
            s = self.ptr_expr(env, t, d - 1)
            if k < 0.75:
                return f"{{ {s} with a := {self.expr(env, 'UInt64', d - 1)} }}"
            return f"{{ {s} with b := {self.ptr_expr(env, 'Array UInt64', d - 1)} }}"
        if t == "Option UInt64":
            if k < 0.6:
                return f"(some {self.expr(env, 'UInt64', d - 1)})"
            return "(none : Option UInt64)"
        if t == "String":
            if k < 0.5:
                return f"(toString {self.expr(env, 'UInt64', d - 1)})"
            return f"({self.ptr_expr(env, t, d - 1)} ++ {self.ptr_expr(env, t, d - 1)})"
        raise ValueError(t)

    def from_ptr(self, env, t, d):
        """A number made from a heap value."""
        r = self.r
        p = r.choice(self.types[len(TYPES):])
        x = self.ptr_expr(env, p, d - 1)
        if p == "Array UInt64":
            i = self.expr(env, "Nat", d - 1)
            e = r.choice([f"({x}).size.toUInt64", f"(let q := {x}; if {i} < q.size then q[{i}]! else 5)", f"(digA {x})"])
        elif p == "ByteArray":
            # ByteArray == (Rt.baEq, inline with --regalloc-inline-eq): of any sizes, of one array with itself, and
            # of 32-byte keys that are equal or differ in one byte
            u, n, v = self.expr(env, "UInt64", d - 1), self.expr(env, "Nat", d - 1), self.expr(env, "UInt8", d - 1)
            u2 = u if r.random() < 0.6 else self.expr(env, "UInt64", d - 1)
            n2 = n if r.random() < 0.6 else self.expr(env, "Nat", d - 1)
            v2 = v if r.random() < 0.6 else self.expr(env, "UInt8", d - 1)
            y = self.ptr_expr(env, p, d - 1)
            e = r.choice([f"({x}).size.toUInt64", f"(digB {x})",
                          f"(if {x} == {y} then (11 : UInt64) else (12 : UInt64))",
                          f"(let q := {x}; if q == q then (13 : UInt64) else (14 : UInt64))",
                          f"(if key32 {u} {n} {v} == key32 {u2} {n2} {v2} then (15 : UInt64) else (16 : UInt64))",
                          f"(let q := key32 {u} {n} {v}; if q == key32 {u2} {n2} {v2} then (17 : UInt64) else digB q)",
                          f"(let q := #[{x}, key32 {u} {n} {v}]; let j := {n} % 2; if q[j]! == key32 {u2} {n2} {v2} then (18 : UInt64) else (q[j]!).size.toUInt64)",
                          f"(let q := #[{x}, {y}]; let j := {n} % 2; digB q[j]! + (q[1 - j]!).size.toUInt64)"])
        elif p == "S":
            # (with chains of reads from a variable: --regalloc-borrow reads them without references of their own)
            y = self.ptr_expr(env, p, d - 1)
            j = self.expr(env, "Nat", d - 1)
            e = r.choice([f"({x}).a", f"(digS {x})", f"({x}).c.toUInt64",
                          f"(let q := #[{x}, {y}]; let j := {j} % 2; digA (q[j]!).b + (q[j]!).a)",
                          f"(let q := #[{x}, {y}]; let j := {j} % 2; (q[j]!).b.size.toUInt64 + digS q[1]!)"])
        elif p == "Option UInt64":
            e = r.choice([f"(digO {x})", f"(match {x} with | some y => y * 2 | none => 9)"])
        else:
            e = f"({x}).length.toUInt64"
        return self.conv(e, "UInt64", t)

    def expr(self, env, t, d):
        r = self.r
        if t in PTRS:
            return self.ptr_expr(env, t, d)
        if len(self.types) > len(TYPES) and d > 0 and r.random() < 0.15:
            return self.from_ptr(env, t, d)
        if d <= 0 or r.random() < 0.2:
            v = self.var(env, t)
            if v and r.random() < 0.75:
                return v
            return lit(r, t)
        k = r.random()
        if t == "Bool":
            if k < 0.55:
                s = r.choice(NUM)
                op = r.choice(["==", "!=", "<", "<=", ">", ">="])
                return f"({self.expr(env, s, d - 1)} {op} {self.expr(env, s, d - 1)})"
            if k < 0.75:
                op = r.choice(["&&", "||"])
                return f"({self.expr(env, 'Bool', d - 1)} {op} {self.expr(env, 'Bool', d - 1)})"
            if k < 0.85:
                return f"(!{self.expr(env, 'Bool', d - 1)})"
        if k < 0.08:
            return f"(if {self.expr(env, 'Bool', d - 1)} then {self.expr(env, t, d - 1)} else {self.expr(env, t, d - 1)})"
        if k < 0.16 and self.funcs:
            c = [f for f in self.funcs if f[2] == t] or self.funcs
            name, ps, res = r.choice(c)
            args = " ".join(f"({self.expr(env, p, d - 2)})" for p in ps)
            return self.conv(f"({name} {args})", res, t)
        if k < 0.24:
            s = r.choice(TYPES)
            return self.conv(self.expr(env, s, d - 1), s, t)
        if t == "Bool":
            return self.expr(env, "Bool", d - 1)
        if t == "Nat":
            op = r.choices(["+", "-", "*", "/", "%", ">>>", "<<<", "&&&", "|||", "^^^"], [4, 4, 1, 2, 2, 2, 2, 2, 2, 2])[0]
            a = self.expr(env, t, d - 1)
            b = self.expr(env, t, d - 1)
            if op == "*":  # keep products small: Nat overflow stops the program (in both builds)
                a = f"({a} % 1000)"
                b = f"({b} % 1000)"
            if op == "<<<":  # mostly representable; a count of 54 or 55 may overflow, to test the check
                a = f"({a} % 1000)"
                b = f"({b} % 56)"
            if op == ">>>":
                b = f"({b} % 70)"
            return f"({a} {op} {b})"
        if k < 0.3:
            return f"(~~~{self.expr(env, t, d - 1)})"
        op = r.choice(["+", "-", "*", "/", "%", "&&&", "|||", "^^^", "<<<", ">>>"])
        if k < 0.36 and t in ("UInt64", "UInt32"):  # a rotate: gen.c's ror pattern
            v = self.var(env, t)
            if v:
                n = r.randrange(1, BITS[t])
                return f"(({v} >>> {n}) ||| ({v} <<< {BITS[t] - n}))"
        return f"({self.expr(env, t, d - 1)} {op} {self.expr(env, t, d - 1)})"

    def stmts(self, env, ret, depth, indent, in_loop):
        r = self.r
        out = []
        pad = "  " * indent
        env = list(env)
        muts = []
        for _ in range(r.randrange(1, 5)):
            k = r.random()
            if k < 0.3 or not muts:
                t = r.choice(self.types)
                n = f"v{len(env)}"
                mut = r.random() < 0.6
                out.append(f"{pad}let {'mut ' if mut else ''}{n} : {t} := {self.expr(env, t, 3)}")
                env.append((n, t))
                if mut:
                    muts.append((n, t))
            elif k < 0.55 and depth > 0:
                n, t = r.choice(muts)
                i = f"i{len(env)}"
                if r.random() < 0.7:
                    out.append(f"{pad}for {i} in [0:{r.randrange(0, 12)}] do")
                    body_env = env + [(i, "Nat")]
                else:
                    c = f"c{len(env)}"
                    out.append(f"{pad}let mut {c} : Nat := 0")
                    out.append(f"{pad}while {c} < {r.randrange(0, 12)} do")
                    out.append(f"{pad}  {c} := {c} + 1")
                    body_env = env + [(c, "Nat")]
                    muts.append((c, "Nat"))
                out.append(f"{pad}  {n} := {self.expr(body_env, t, 3)}")
                if r.random() < 0.3:
                    out.append(f"{pad}  if {self.expr(body_env, 'Bool', 2)} then break")
                if r.random() < 0.2:
                    out.append(f"{pad}  if {self.expr(body_env, 'Bool', 2)} then continue")
                if r.random() < 0.2:
                    out.append(f"{pad}  if {self.expr(body_env, 'Bool', 2)} then return {self.expr(body_env, ret, 2)}")
                if r.random() < 0.5:
                    m2, t2 = r.choice(muts)
                    out.append(f"{pad}  {m2} := {self.expr(body_env, t2, 2)}")
            elif k < 0.7:
                n, t = r.choice(muts)
                out.append(f"{pad}if {self.expr(env, 'Bool', 2)} then")
                out.append(f"{pad}  {n} := {self.expr(env, t, 3)}")
                if r.random() < 0.5:
                    out.append(f"{pad}else")
                    out.append(f"{pad}  {n} := {self.expr(env, t, 3)}")
            elif k < 0.8:
                s = r.choice(NUM)
                sv = self.var(env, s) or lit(r, s)
                n, t = r.choice(muts)
                out.append(f"{pad}match {sv} with")
                vals = r.sample([0, 1, 2, 3, 5, 7, 255], r.randrange(1, 4))
                for v in vals:
                    out.append(f"{pad}| {v} => {n} := {self.expr(env, t, 2)}")
                out.append(f"{pad}| _ => {n} := {self.expr(env, t, 2)}")
            else:
                n, t = r.choice(muts)
                out.append(f"{pad}{n} := {self.expr(env, t, 3)}")
        out.append(f"{pad}return {self.expr(env, ret, 3)}")
        return out

    def func(self, i):
        r = self.r
        ps = [r.choice(self.types) for _ in range(r.randrange(0, 5))]
        ret = r.choice(self.types)
        env = [(f"p{j}", t) for j, t in enumerate(ps)]
        params = " ".join(f"(p{j} : {t})" for j, t in enumerate(ps))
        name = f"f{i}"
        if r.random() < 0.3:
            body = [f"def {name} {params} : {ret} :=", "  " + self.expr(env, ret, 5)]
        else:
            body = [f"def {name} {params} : {ret} := Id.run do"] + self.stmts(env, ret, 2, 1, False)
        self.funcs.append((name, ps, ret))
        return "\n".join(body)

    def program(self, nfuncs):
        defs = [self.func(i) for i in range(nfuncs)]
        main = ["def main : IO Unit := do"]
        for name, ps, ret in self.funcs:
            for _ in range(3):
                args = " ".join(f"({self.expr([], p, 2)})" if p in PTRS else lit(self.r, p) for p in ps)
                call = f"{name} {args}"
                if ret in DIGEST:
                    call = f"{DIGEST[ret]} ({call})"
                main.append(f'  IO.println s!"{name} {{{call}}}"')
        pre = PRELUDE if len(self.types) > len(TYPES) else ""
        return pre + "\n\n".join(defs) + "\n\n" + "\n".join(main) + "\n"


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, **kw)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--programs", type=int, default=20)
    ap.add_argument("--functions", type=int, default=30)
    ap.add_argument("--leanc", default="build/leanc")
    ap.add_argument("--run", default="")
    ap.add_argument("--keep", default="build/regalloc-fuzz")
    ap.add_argument("--timeout", type=int, default=600, help="seconds a program may run (with --run's waiting, if it waits)")
    ap.add_argument("--flags", default="--regalloc", help="the new side's leanc flags")
    ap.add_argument("--pointers", action="store_true", help="heap values too: arrays, byte arrays, structures, options, strings")
    a = ap.parse_args()
    os.makedirs(a.keep, exist_ok=True)
    pre = a.run.split()
    same = differ = bad = funcs = 0
    for p in range(a.programs):
        seed = a.seed + p
        src = Gen(random.Random(seed), a.pointers).program(a.functions)
        base = os.path.join(a.keep, f"fuzz{seed}")
        with open(base + ".lean", "w") as f:
            f.write(src)
        res = {}
        for side, flags in (("old", []), ("new", a.flags.split() + ["-v"])):
            c = run(pre + [a.leanc] + flags + ["-I", "rt", "-I", "lib", "-o", f"{base}.{side}", base + ".lean"])
            if c.returncode != 0:
                res[side] = None
                if side == "old":
                    err = [l for l in c.stderr.decode(errors="replace").splitlines() if "warning" not in l and l.strip()]
                    print(f"seed {seed}: {err[0] if err else '?'}")
                    break
                res[side] = ("compile failed", c.stderr.decode(errors="replace"), 255)
                continue
            if side == "new":
                for line in c.stderr.decode(errors="replace").splitlines():
                    if "register-allocating backend:" in line:
                        funcs += int(line.split(":")[2].split()[0])
            try:
                x = run(pre + [f"{base}.{side}"], timeout=a.timeout)
                res[side] = (x.stdout, x.stderr, x.returncode)
            except subprocess.TimeoutExpired:
                res[side] = ("timeout", "", -1)
        if res.get("old") is None:
            bad += 1
            print(f"seed {seed}: gen.c does not compile it (the generator's fault)")
            continue
        if res["old"] == res["new"]:
            same += 1
            for side in ("old", "new"):
                os.remove(f"{base}.{side}")
            os.remove(base + ".lean")
        else:
            differ += 1
            print(f"seed {seed}: DIFFERS (kept {base}.lean)")
            o, n = res["old"], res["new"]
            print(f"  exit {o[2]} vs {n[2]}")
            ol = o[0].splitlines() if isinstance(o[0], bytes) else [o[0]]
            nl = n[0].splitlines() if isinstance(n[0], bytes) else [n[0]]
            for x, y in zip(ol, nl):
                if x != y:
                    print(f"  {x!r} vs {y!r}")
                    break
            if o[1] != n[1]:
                print(f"  stderr {o[1][:200]!r} vs {n[1][:200]!r}")
    print(f"{same} same, {differ} differ, {bad} not compiled by gen.c; --regalloc compiled {funcs} functions")
    sys.exit(1 if differ else 0)


if __name__ == "__main__":
    main()
