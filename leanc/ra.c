// The register-allocating backend (`leanc --regalloc`).
//
// gen.c walks the typed IR once and puts every intermediate value in rax, the stack or a frame slot. This
// backend lowers a function to a linear IR over virtual registers, finds where each one is live, and gives
// them machine registers by linear scan (Poletto and Sarkar), spilling to frame slots when there are too few.
//
// It keeps gen.c's contract at every function boundary (arguments at [rsp + 8*i] at the call, the callee owns
// them, the result in rax, rbx, rbp and r12-r15 preserved), so functions from the two backends call each
// other freely: it compiles the functions it supports and gen.c the rest. It follows gen.c's evaluation order
// (live.c's contract: compound operands first, then the deferred ones), so every value and every reference
// count is what gen.c's code would make.
//
// What it supports so far: functions whose locals, parameters and result are all plain numbers (no heap
// objects): arithmetic with Nat's checks, comparisons, let, if, match on numbers, loops, blocks and early
// returns, calls, scalar constants, memory loads and stores, syscall, rdtsc and pause.
#include "gen.h"

int ra_funcs, ra_bytes;

// ------------------------------------------------------------------------ IR
// Operands are register numbers: below 16 a machine register (a fixed operand: a call's result, a division's
// rax and rdx, a syscall's arguments), from 16 on a virtual register.
enum { NPHYS = 16 };

enum {
  I_LABEL = 1, // label
  I_JMP,       // label
  I_JCC,       // cc, label: on the flags the instruction before set
  I_PANIC,     // cc (-1: always), imm = kind, aux = line: to the function's panic stub
  I_LI,        // d = imm (a move: the flags stay)
  I_MOV,       // d = a
  I_ALU,       // d (aux) = a: ALU_*
  I_ALUI,      // d (aux) = imm
  I_CMP,       // flags of d - a
  I_CMPI,      // flags of d - imm
  I_TEST,      // flags of d & d
  I_SETCC,     // d = cc ? 1 : 0
  I_CMOV,      // if cc: d = a
  I_IMUL,      // d *= a
  I_NOT,       // d = ~d
  I_SHI,       // d = d shifted (aux: 1 ror, 4 shl, 5 shr) by imm, w = 64-bit
  I_SHCL,      // d = d shifted by cl (rcx)
  I_TRUNC,     // d = its low aux bits (8, 16, 32)
  I_MULX,      // rdx:rax = rax * a
  I_DIVX,      // rax = rax / a (aux 0) or rax % a (aux 1), rdx being 0; imm: a may be 0 (x / 0 = 0, x % 0 = x)
  I_LOAD,      // d = zero-extended aux bits at [a + imm]
  I_STORE,     // aux bits at [a + imm] = d
  I_LDPARAM,   // d = parameter imm
  I_SUBRSP,    // rsp -= imm
  I_ADDRSP,    // rsp += imm
  I_STARG,     // [rsp + imm] = a
  I_STARGI,    // [rsp + imm] = imm2 (sign-extended 32 bits)
  I_CALL,      // aux = label
  I_GLOBAL,    // d = the value of global aux (calls its initialiser the first time)
  I_SYSCALL,
  I_RDTSC,     // rax = the time stamp counter
  I_PAUSE,
  I_RET,       // the epilogue: the result is in rax
  I_SPLD,      // d = [rbp + imm] (inserted by the allocator for a spilled register)
  I_SPST,      // [rbp + imm] = d
  I_INCM,      // inc qword [a]
  I_DECM,      // dec qword [a]: the flags say whether it reached zero
  I_CMPM8,     // flags of qword [a + imm] - imm2 (a byte, sign-extended)
  I_CMPRM,     // flags of d - qword [a + imm]
  I_STI,       // qword [a + imm] = imm2 (32 bits, sign-extended)
  I_LOADX,     // d = zero-extended aux bits at [a + (b << w) + imm]
  I_STOREX,    // aux bits at [a + (b << w) + imm] = d
  I_CALLSAVE,  // a call of label aux, the arguments on the stack, keeping every register live across it; w: it
               // has a result (in rax)
  I_COLDB,     // the code from here to I_COLDE goes after the function: a path seldom taken
  I_COLDE,
  I_REP,       // rep movsb (aux 0xA4: rdi, rsi, rcx) or rep stosb (aux 0xAA: rdi, al, rcx)
  I_MEMEQ,     // rax = whether the rcx bytes at rsi and rdi are equal
  I_ATOM,      // aux = IN_CAS32 or IN_CAS64 (lock cmpxchg [rdi], rsi, expecting rax), IN_XADD64, IN_XCHG32 ([rdi], rax)
  I_MCALL,     // call rax, with rdi, rsi and rdx (IN_CALL)
  I_BLOB,      // emit_blob(aux), on fixed registers
  I_NOP,
};

typedef struct {
  u8 op, w;
  signed char cc;
  u8 nargs;     // I_CALLSAVE: how many arguments
  int d, a, b;
  int aux;
  i64 imm, imm2;
  int args[4];  // I_CALLSAVE: the arguments' registers (0: the number in iargs)
  i64 iargs[4];
} Ins;

static Ins *ins;
static int nins, capins;
static int nvregs;           // virtual registers are NPHYS .. nvregs-1
static Func *cur_fn;

static int newv(void) { return nvregs++; }

static Ins *emit(int op) {
  if (nins == capins) {
    int cap = capins ? capins * 2 : 1024;
    Ins *n = xalloc(sizeof(Ins) * (u64)cap);
    memcpy(n, ins, sizeof(Ins) * (u64)nins);
    ins = n;
    capins = cap;
  }
  Ins *i = &ins[nins++];
  memset(i, 0, sizeof *i);
  i->op = (u8)op;
  i->w = 1;
  return i;
}
static void e_label(int l) { emit(I_LABEL)->aux = l; }
static void e_jmp(int l) { emit(I_JMP)->aux = l; }
static void e_jcc(int cc, int l) {
  Ins *i = emit(I_JCC);
  i->cc = (signed char)cc;
  i->aux = l;
}
static void e_li(int d, u64 v) {
  Ins *i = emit(I_LI);
  i->d = d;
  i->imm = (i64)v;
}
static void e_mov(int d, int a) {
  Ins *i = emit(I_MOV);
  i->d = d;
  i->a = a;
}
static void e_alu(int op, int d, int a) {
  Ins *i = emit(I_ALU);
  i->aux = op;
  i->d = d;
  i->a = a;
}
static void e_alui(int op, int d, i64 imm) {
  Ins *i = emit(I_ALUI);
  i->aux = op;
  i->d = d;
  i->imm = imm;
}
static void e_cmp(int d, int a) {
  Ins *i = emit(I_CMP);
  i->d = d;
  i->a = a;
}
static void e_cmpi(int d, i64 imm) {
  Ins *i = emit(I_CMPI);
  i->d = d;
  i->imm = imm;
}
static void e_test(int d) { emit(I_TEST)->d = d; }
static void e_one(int op, int d) { emit(op)->d = d; }
static void e_cmov(int cc, int d, int a) {
  Ins *i = emit(I_CMOV);
  i->cc = (signed char)cc;
  i->d = d;
  i->a = a;
}
static void e_shi(int kind, bool w64, int d, int n) {
  Ins *i = emit(I_SHI);
  i->aux = kind;
  i->w = w64;
  i->d = d;
  i->imm = n;
}
static void e_shcl(int kind, bool w64, int d) {
  Ins *i = emit(I_SHCL);
  i->aux = kind;
  i->w = w64;
  i->d = d;
}
static void e_trunc(int d, int bits) {
  if (bits != 8 && bits != 16 && bits != 32) return;
  Ins *i = emit(I_TRUNC);
  i->d = d;
  i->aux = bits;
}

// What an instruction reads and writes, machine registers included, and which machine registers it clobbers
// beyond those (a call: every register a callee need not keep).
#define CALLER_SAVED ((1u << RAX) | (1u << RCX) | (1u << RDX) | (1u << RSI) | (1u << RDI) | (1u << R8) | (1u << R9) | (1u << R10) | (1u << R11))

static int ins_uses(Ins *i, int *u) {
  int n = 0;
  switch (i->op) {
  case I_MOV: u[n++] = i->a; break;
  case I_ALU: case I_CMP: case I_CMOV: case I_IMUL: u[n++] = i->d; u[n++] = i->a; break;
  case I_ALUI: case I_CMPI: case I_TEST: case I_NOT: case I_SHI: case I_TRUNC: u[n++] = i->d; break;
  case I_SHCL: u[n++] = i->d; u[n++] = RCX; break;
  case I_MULX: u[n++] = RAX; u[n++] = i->a; break;
  case I_DIVX: u[n++] = RAX; u[n++] = RDX; u[n++] = i->a; break;
  case I_LOAD: u[n++] = i->a; break;
  case I_STORE: u[n++] = i->a; u[n++] = i->d; break;
  case I_STARG: u[n++] = i->a; break;
  case I_SYSCALL: u[n++] = RAX; u[n++] = RDI; u[n++] = RSI; u[n++] = RDX; u[n++] = R10; u[n++] = R8; u[n++] = R9; break;
  case I_RET: if (i->aux) u[n++] = RAX; break;
  case I_SPST: u[n++] = i->d; break;
  case I_INCM: case I_DECM: case I_CMPM8: case I_STI: u[n++] = i->a; break;
  case I_CMPRM: u[n++] = i->d; u[n++] = i->a; break;
  case I_LOADX: u[n++] = i->a; u[n++] = i->b; break;
  case I_STOREX: u[n++] = i->a; u[n++] = i->b; u[n++] = i->d; break;
  case I_CALLSAVE:
    for (int k = 0; k < i->nargs; k++)
      if (i->args[k]) u[n++] = i->args[k];
    break;
  case I_REP: u[n++] = RDI; u[n++] = i->aux == 0xA4 ? RSI : RAX; u[n++] = RCX; break;
  case I_MEMEQ: u[n++] = RSI; u[n++] = RDI; u[n++] = RCX; break;
  case I_ATOM:
    u[n++] = RDI; u[n++] = RAX;
    if (i->aux == IN_CAS32 || i->aux == IN_CAS64) u[n++] = RSI;
    break;
  case I_MCALL: u[n++] = RAX; u[n++] = RDI; u[n++] = RSI; u[n++] = RDX; break;
  case I_BLOB:
    if (i->aux != IN_ZERORUN && i->aux != IN_PLAINRUN) u[n++] = RDI;
    u[n++] = RSI; u[n++] = RCX;
    break;
  }
  return n;
}
static int ins_defs(Ins *i, int *d) {
  int n = 0;
  switch (i->op) {
  case I_LI: case I_MOV: case I_ALU: case I_ALUI: case I_SETCC: case I_CMOV: case I_IMUL: case I_NOT: case I_SHI:
  case I_SHCL: case I_TRUNC: case I_LOAD: case I_LDPARAM: case I_GLOBAL: case I_SPLD:
    d[n++] = i->d;
    break;
  case I_MULX: case I_DIVX: case I_RDTSC: d[n++] = RAX; d[n++] = RDX; break;
  case I_CALL: d[n++] = RAX; break;
  case I_SYSCALL: d[n++] = RAX; break;
  case I_LOADX: d[n++] = i->d; break;
  case I_CALLSAVE: if (i->w) d[n++] = RAX; break;
  case I_REP: d[n++] = RDI; d[n++] = RCX; if (i->aux == 0xA4) d[n++] = RSI; break;
  case I_MEMEQ: d[n++] = RAX; d[n++] = RSI; d[n++] = RDI; d[n++] = RCX; break;
  case I_ATOM: case I_MCALL: d[n++] = RAX; break;
  case I_BLOB:
    if (i->aux == IN_MOVE) { d[n++] = RAX; d[n++] = RDX; d[n++] = RSI; d[n++] = RDI; d[n++] = RCX; }
    else if (i->aux != IN_SHA256) { d[n++] = RAX; d[n++] = RDX; }
    break;
  }
  return n;
}
static u32 ins_clobbers(Ins *i) {
  switch (i->op) {
  case I_CALL: case I_GLOBAL: return CALLER_SAVED;
  case I_SYSCALL: return (1u << RCX) | (1u << R11);
  case I_MCALL: return CALLER_SAVED;
  case I_BLOB: return i->aux == IN_SHA256 ? CALLER_SAVED : 0;
  }
  return 0;
}

// ------------------------------------------------------------------ lowering
static int *var_reg;     // Var id -> its virtual register (0: no value)
static bool *var_mut;    // Var id -> assigned somewhere after its definition
static bool *is_var_reg; // virtual register -> it is some variable's
static int cap_isvar;
static int ret_reg, exit_label;

typedef struct RLoop {
  int brk, cont, depth;
  struct RLoop *up;
} RLoop;
static RLoop *rloop;

static bool has_value(Type *t) {
  t = ty_strip(t);
  return t->kind != K_UNIT && t->kind != K_NEVER;
}

static int vreg_of(Var *v) {
  if (!has_value(v->type)) return 0;
  if (v->id < 0 || v->id >= cur_fn->nvars || cur_fn->vars[v->id] != v) fatal("internal: ra: a variable of another function in %s", cur_fn->name);
  if (!var_reg[v->id]) {
    var_reg[v->id] = newv();
    if (var_reg[v->id] >= cap_isvar) {
      int cap = (var_reg[v->id] > cap_isvar ? var_reg[v->id] : cap_isvar) * 2 + 256;
      bool *n = xalloc(sizeof(bool) * (u64)cap); // (bool is an int here: leanc.h)
      memcpy(n, is_var_reg, sizeof(bool) * (u64)cap_isvar);
      is_var_reg = n;
      cap_isvar = cap;
    }
    is_var_reg[var_reg[v->id]] = true;
  }
  return var_reg[v->id];
}
static bool is_varv(int v) { return v >= NPHYS && v < cap_isvar && is_var_reg[v]; }

// A register that is this value's alone, to be changed in place: a variable's is copied first.
static int own(int v) {
  if (!is_varv(v)) return v;
  int t = newv();
  e_mov(t, v);
  return t;
}

static void check(Expr *e, int cc, int kind) {
  if (e->safe != 1 && !e->kernel) {
    Ins *i = emit(I_PANIC);
    i->cc = (signed char)cc;
    i->imm = kind;
    i->aux = e->line;
  } else if (opt_keep_checks) {
    Ins *i = emit(I_PANIC);
    i->cc = (signed char)cc;
    i->imm = PANIC_PROOF;
    i->aux = e->line;
  }
}

static int lower(Expr *e);

static bool is_simple(Expr *e) {
  if (e->kind == E_INT) return e->num <= 0x7fffffffull;
  return e->kind == E_LOCAL && !ty_is_ptr(e->type);
}
static bool small(Expr *e) { return e->kind == E_INT && e->num <= 0x7fffffffull; }

// Evaluates a, then b. A variable read first and changed by the second operand's evaluation keeps the value
// it had when it was read, as in gen.c, which reads it into rax first.
static void lower_two(Expr *a, Expr *b, int *va, int *vb) {
  *va = lower(a);
  if (a->kind == E_LOCAL && var_mut[a->var->id] && !is_simple(b)) *va = own(*va);
  *vb = lower(b);
}

static int cmp_cc(int op) {
  switch (op) {
  case OP_EQ: return CC_E;
  case OP_NE: return CC_NE;
  case OP_LT: return CC_B;
  case OP_LE: return CC_BE;
  case OP_GT: return CC_A;
  default: return CC_AE;
  }
}
static bool is_cmp(Expr *e) { return e->kind == E_OP && e->num >= OP_EQ && e->num <= OP_GE; }

static void lower_cmp_flags(Expr *e) {
  Expr *a = e->args[0], *b = e->args[1];
  if (small(b)) {
    e_cmpi(lower(a), (i64)b->num);
    return;
  }
  int va, vb;
  lower_two(a, b, &va, &vb);
  e_cmp(va, vb);
}

static void lower_branch(Expr *e, int label, bool when) {
  if (is_cmp(e)) {
    lower_cmp_flags(e);
    int cc = cmp_cc((int)e->num);
    e_jcc(when ? cc : cc ^ 1, label);
    return;
  }
  if (e->kind == E_OP && e->num == OP_LNOT) {
    lower_branch(e->args[0], label, !when);
    return;
  }
  if (e->kind == E_INT) {
    if ((e->num != 0) == when) e_jmp(label);
    return;
  }
  if (e->kind == E_IF && ty_strip(e->type) == ty_bool) {
    if (e->c->kind == E_INT && e->c->num == 0) { // a && b
      if (!when) {
        lower_branch(e->a, label, false);
        lower_branch(e->b, label, false);
      } else {
        int skip = new_label();
        lower_branch(e->a, skip, false);
        lower_branch(e->b, label, true);
        e_label(skip);
      }
      return;
    }
    if (e->b->kind == E_INT && e->b->num == 1) { // a || b
      if (when) {
        lower_branch(e->a, label, true);
        lower_branch(e->c, label, true);
      } else {
        int skip = new_label();
        lower_branch(e->a, skip, true);
        lower_branch(e->c, label, false);
        e_label(skip);
      }
      return;
    }
  }
  int v = lower(e);
  e_test(v);
  e_jcc(when ? CC_NE : CC_E, label);
}

static int log2_exact(u64 v) {
  if (!v || (v & (v - 1))) return -1;
  int n = 0;
  while (v >>= 1) n++;
  return n;
}

static int lower_arith(Expr *e) {
  int op = (int)e->num;
  Expr *a = e->args[0], *b = e->args[1];
  Type *t = ty_strip(e->type);
  bool nat = t->kind == K_NAT;
  int bits = ty_bits(t);
  switch (op) {
  case OP_ADD: case OP_AND: case OP_OR: case OP_XOR: {
    int alu = op == OP_ADD ? ALU_ADD : op == OP_AND ? ALU_AND : op == OP_OR ? ALU_OR : ALU_XOR;
    if (!nat && (op == OP_OR || op == OP_XOR) && (bits == 32 || bits == 64) && a->kind == E_OP && b->kind == E_OP) {
      Expr *r = a->num == OP_SHR ? a : b, *l = a->num == OP_SHR ? b : a;
      if (r->num == OP_SHR && l->num == OP_SHL && r->args[1]->kind == E_INT && l->args[1]->kind == E_INT &&
          r->args[0]->kind == E_LOCAL && l->args[0]->kind == E_LOCAL && r->args[0]->var == l->args[0]->var &&
          r->args[1]->num > 0 && r->args[1]->num < (u64)bits && r->args[1]->num + l->args[1]->num == (u64)bits) {
        int v = own(lower(r->args[0]));
        e_shi(1, bits == 64, v, (int)r->args[1]->num);
        return v;
      }
    }
    int v;
    if (is_simple(b)) {
      v = own(lower(a));
      if (b->kind == E_INT) e_alui(alu, v, (i64)b->num);
      else e_alu(alu, v, lower(b));
    } else if (is_simple(a)) {
      v = own(lower(b));
      if (a->kind == E_INT) e_alui(alu, v, (i64)a->num);
      else e_alu(alu, v, lower(a));
    } else {
      int va, vb;
      lower_two(a, b, &va, &vb);
      v = own(va);
      e_alu(alu, v, vb);
    }
    if (op == OP_ADD) {
      if (nat) check(e, CC_B, PANIC_NAT_OVERFLOW);
      else e_trunc(v, bits);
    }
    return v;
  }
  case OP_SUB: {
    int v;
    if (small(b)) {
      v = own(lower(a));
      e_alui(ALU_SUB, v, (i64)b->num);
    } else {
      int va, vb;
      lower_two(a, b, &va, &vb);
      v = own(va);
      e_alu(ALU_SUB, v, vb);
    }
    if (nat) { // truncated subtraction: a - b = 0 when b > a
      int z = newv();
      e_li(z, 0);
      e_cmov(CC_B, v, z);
    } else {
      e_trunc(v, bits);
    }
    return v;
  }
  case OP_MUL: {
    int va, vb;
    lower_two(a, b, &va, &vb);
    if (nat) {
      e_mov(RAX, va);
      emit(I_MULX)->a = vb;
      check(e, CC_B, PANIC_NAT_OVERFLOW);
      int v = newv();
      e_mov(v, RAX);
      return v;
    }
    int v = own(va);
    Ins *i = emit(I_IMUL);
    i->d = v;
    i->a = vb;
    e_trunc(v, bits);
    return v;
  }
  case OP_DIV: case OP_MOD: {
    if (b->kind == E_INT && log2_exact(b->num) >= 0) {
      int v = own(lower(a));
      int k = log2_exact(b->num);
      if (op == OP_DIV) {
        if (k) e_shi(5, true, v, k);
      } else if (b->num - 1 <= 0x7fffffff) {
        e_alui(ALU_AND, v, (i64)(b->num - 1));
      } else {
        int m = newv();
        e_li(m, b->num - 1);
        e_alu(ALU_AND, v, m);
      }
      return v;
    }
    int va, vb;
    lower_two(a, b, &va, &vb);
    e_mov(RAX, va);
    e_li(RDX, 0);
    Ins *i = emit(I_DIVX);
    i->a = vb;
    i->aux = op == OP_MOD;
    i->imm = !(b->kind == E_INT && b->num != 0);
    int v = newv();
    e_mov(v, RAX);
    return v;
  }
  case OP_SHL: case OP_SHR: {
    int kind = op == OP_SHL ? 4 : 5;
    if (b->kind == E_INT) {
      int v = own(lower(a));
      u64 n = b->num;
      if (nat) {
        if (n >= 64) {
          if (op == OP_SHR) {
            e_li(v, 0);
          } else { // only 0 <<< n stays representable
            if (emits_check(e)) {
              e_test(v);
              check(e, CC_NE, PANIC_NAT_OVERFLOW);
            }
          }
        } else if (n) {
          if (op == OP_SHL && emits_check(e)) {
            int h = newv();
            e_mov(h, v);
            e_shi(5, true, h, (int)(64 - n));
            e_test(h);
            check(e, CC_NE, PANIC_NAT_OVERFLOW);
          }
          e_shi(kind, true, v, (int)n);
        }
      } else {
        n %= (u64)bits; // Lean: the shift amount is taken modulo the width
        if (n) e_shi(kind, bits == 64, v, (int)n);
        if (op == OP_SHL) e_trunc(v, bits);
      }
      return v;
    }
    int va, vb;
    lower_two(a, b, &va, &vb);
    int v = own(va);
    if (nat && op == OP_SHL && emits_check(e) && v == va) { // the check compares with va as it was
      v = newv();
      e_mov(v, va);
    }
    if (nat) {
      if (op == OP_SHR) {
        e_mov(RCX, vb);
        e_shcl(5, true, v);
        e_cmpi(RCX, 64);
        int z = newv();
        e_li(z, 0);
        e_cmov(CC_AE, v, z);
      } else {
        e_mov(RCX, vb);
        if (emits_check(e)) { // a count of 64 or more leaves 64 bits unless the number is 0: 0 <<< n = 0
          e_cmpi(RCX, 64);
          int s = newv();
          e_li(s, 0);
          e_cmov(CC_AE, s, va);
          e_test(s);
          check(e, CC_NE, PANIC_NAT_OVERFLOW);
        }
        e_shcl(4, true, v);
        if (emits_check(e)) {
          int u = newv();
          e_mov(u, v);
          e_shcl(5, true, u);
          e_cmp(u, va);
          check(e, CC_NE, PANIC_NAT_OVERFLOW);
        }
      }
    } else {
      int c = vb;
      if (bits < 32) {
        c = own(vb);
        e_alui(ALU_AND, c, bits - 1);
      }
      e_mov(RCX, c);
      e_shcl(kind, bits == 64, v);
      if (op == OP_SHL) e_trunc(v, bits);
    }
    return v;
  }
  }
  fatal("internal: ra: arithmetic op %d", op);
}

// ------------------------------------------------------- reference counting
// The pointer variables in scope, as gen.c keeps them: released when their scope ends (or a jump leaves it),
// unless moved out, which leaves 0 behind.
static Var *rscope[4096];
static int nrscope;
typedef struct {
  Expr *e;
  int depth;
} RBlock;
static RBlock rblocks[512];
static int nrblocks;

static void scope_push(Var *v) {
  if (!ty_is_ptr(v->type)) return;
  if (nrscope == 4096) fatal("scope too deep");
  rscope[nrscope++] = v;
}

// A call on a path seldom taken: placed after the function, it keeps every register live there.
static Ins *e_callsave(int label, bool result) {
  Ins *c = emit(I_CALLSAVE);
  c->aux = label;
  c->w = result;
  return c;
}
static void arg_reg(Ins *c, int v) { c->args[c->nargs++] = v; }
static void arg_imm(Ins *c, i64 imm) {
  c->iargs[c->nargs] = imm;
  c->args[c->nargs++] = 0;
}

// Drops the reference in x: the count goes down, and at zero the drop routine runs (out of line).
static void e_release(int x, Type *t) {
  emit(I_DECM)->a = x;
  int cold = new_label(), back = new_label();
  e_jcc(CC_E, cold);
  e_jmp(back);
  emit(I_COLDB);
  e_label(cold);
  arg_reg(e_callsave(drop_label(t), false), x);
  e_jmp(back);
  emit(I_COLDE);
  e_label(back);
}

static void release_var(Var *v) {
  int x = vreg_of(v);
  int skip = 0;
  if (v->moved) {
    skip = new_label();
    e_test(x);
    e_jcc(CC_E, skip);
  }
  e_release(x, v->type);
  if (skip) e_label(skip);
}
static void cleanup_to(int depth) {
  for (int i = nrscope - 1; i >= depth; i--) release_var(rscope[i]);
}
static void scope_pop_to(int depth) {
  cleanup_to(depth);
  nrscope = depth;
}

// x unless it is shared: then `label` (Rt.arrUnique and the like) makes a copy of its own, which becomes x.
static void e_unique(int x, int label, int extra) {
  Ins *c = emit(I_CMPM8);
  c->a = x;
  c->imm = 0;
  c->imm2 = 1;
  int cold = new_label(), back = new_label();
  e_jcc(CC_NE, cold);
  e_jmp(back);
  emit(I_COLDB);
  e_label(cold);
  Ins *k = e_callsave(label, true);
  arg_reg(k, x);
  if (extra >= 0) arg_imm(k, extra);
  e_mov(x, RAX);
  e_jmp(back);
  emit(I_COLDE);
  e_label(back);
}

// A new block of `size` bytes: from its free list when that has one, else by Rt.alloc (out of line).
static int e_alloc(u32 size) {
  int d = newv();
  if (size > SMALL_MOST) {
    arg_imm(e_callsave(rt_label("Rt.alloc"), true), size);
    e_mov(d, RAX);
    return d;
  }
  int p = newv(), n = newv();
  e_li(p, free_list(size));
  Ins *l = emit(I_LOAD);
  l->d = d, l->a = p, l->aux = 64;
  e_test(d);
  int cold = new_label(), back = new_label();
  e_jcc(CC_E, cold);
  l = emit(I_LOAD);
  l->d = n, l->a = d, l->aux = 64;
  Ins *s = emit(I_STORE);
  s->a = p, s->d = n, s->aux = 64;
  e_jmp(back);
  emit(I_COLDB);
  e_label(cold);
  arg_imm(e_callsave(rt_label("Rt.alloc"), true), size);
  e_mov(d, RAX);
  e_jmp(back);
  emit(I_COLDE);
  e_label(back);
  return d;
}

// Gives back the block at x, of `size` bytes, as Rt.free does.
static void e_free(int x, u32 size) {
  if (size > SMALL_MOST) {
    Ins *c = e_callsave(rt_label("Rt.free"), false);
    arg_reg(c, x);
    arg_imm(c, size);
    return;
  }
  int p = newv(), n = newv();
  e_li(p, free_list(size));
  Ins *l = emit(I_LOAD);
  l->d = n, l->a = p, l->aux = 64;
  Ins *s = emit(I_STORE);
  s->a = x, s->d = n, s->aux = 64;
  s = emit(I_STORE);
  s->a = p, s->d = x, s->aux = 64;
}

static int e_load(int base, i64 disp, int bits) {
  Ins *l = emit(I_LOAD);
  l->d = newv(), l->a = base, l->imm = disp, l->aux = bits;
  return l->d;
}
static void e_store(int base, i64 disp, int v, int bits) {
  Ins *s = emit(I_STORE);
  s->a = base, s->imm = disp, s->d = v, s->aux = bits;
}
static void e_sti(int base, i64 disp, u32 imm) {
  Ins *s = emit(I_STI);
  s->a = base, s->imm = disp, s->imm2 = (i64)(int)imm;
}
static void e_incm(int x) { emit(I_INCM)->a = x; }
static int e_loadx(int base, int index, int shift, int bits) {
  Ins *l = emit(I_LOADX);
  l->d = newv(), l->a = base, l->b = index, l->w = (u8)shift, l->imm = 24, l->aux = bits;
  return l->d;
}
static void e_storex(int base, int index, int shift, int v, int bits) {
  Ins *s = emit(I_STOREX);
  s->a = base, s->b = index, s->w = (u8)shift, s->imm = 24, s->d = v, s->aux = bits;
}
static void e_cmprm(int d, int base, i64 disp) {
  Ins *c = emit(I_CMPRM);
  c->d = d, c->a = base, c->imm = disp;
}
static void e_cmpm8(int base, i64 disp, int imm) {
  Ins *c = emit(I_CMPM8);
  c->a = base, c->imm = disp, c->imm2 = imm;
}

// --------------------------------------------------------------- operands
// A borrowed pointer (or a number) reachable through a path of fields from a variable or a constant.
static int lower_path(Expr *e) {
  if (e->kind == E_LOCAL) return vreg_of(e->var);
  if (e->kind == E_GLOBAL) {
    Ins *i = emit(I_GLOBAL);
    i->d = newv();
    i->aux = e->glob->index;
    i->imm = (i64)global_addr(e->glob);
    return i->d;
  }
  return e_load(lower_path(e->a), 16 + 8 * (i64)e->num, 64);
}

// A deferred operand, read when the operator runs: borrowed (no new reference), or owned as an E_LOCAL is.
static int lower_deferred(Expr *a, char mode) {
  if (a->kind == E_LOCAL && mode == 'b') return vreg_of(a->var);
  if (a->kind != E_LOCAL && a->kind != E_INT && a->kind != E_STR) return lower_path(a);
  return lower(a);
}

// The operator's operands in live.c's order: the compound ones first, in order, then the deferred ones.
// temps[i]: a borrowed operand that is a new reference all the same, to release after the operator.
// An operand that only reads: what comes after it cannot change a variable through it.
static bool reads_only(Expr *a) { return (a->kind == E_LOCAL && !a->move) || a->kind == E_INT || a->kind == E_STR; }

static void lower_operands(Expr **args, int n, const char *modes, int *vs, bool *temps) {
  // in live.c's order: the compound operands, then the deferred ones
  int order[66], k = 0; // (a structure update has up to 65)
  for (int i = 0; i < n; i++)
    if (!operand_deferred(args[i], modes[i])) order[k++] = i;
  for (int i = 0; i < n; i++)
    if (operand_deferred(args[i], modes[i])) order[k++] = i;
  for (int q = 0; q < n; q++) {
    int i = order[q];
    bool deferred = operand_deferred(args[i], modes[i]);
    temps[i] = !deferred && modes[i] == 'b' && ty_is_ptr(args[i]->type);
    vs[i] = deferred ? lower_deferred(args[i], modes[i]) : lower(args[i]);
    // A variable's own register is the value only until the variable changes: a later operand may move it
    // (#[x, x] leaves 0 in x before the stores) or assign it. Then the value goes into a register of its own.
    if (is_varv(vs[i]))
      for (int r = q + 1; r < n; r++)
        if (!reads_only(args[order[r]])) {
          int c = newv();
          e_mov(c, vs[i]);
          vs[i] = c;
          break;
        }
  }
}

// A call with gen.c's convention: the arguments in an area on the stack, filled as live.c orders them (a
// compound operand's value goes there as soon as it is made), `extra` more numbers after them.
// Rt.baEq inline (--regalloc-inline-eq): true for the same array; false for different sizes; for two arrays of
// 32 bytes (addresses, hashes), their four words compared here; any other size by Rt.baEq, out of line.
static int lower_baeq(Expr *e) {
  char modes[64];
  op_modes(e, modes);
  int vs[2];
  bool temps[2];
  lower_operands(e->args, 2, modes, vs, temps);
  int a = vs[0], b = vs[1], r = newv();
  int no = new_label(), slow = new_label(), done = new_label();
  e_li(r, 1);
  e_cmp(a, b);
  e_jcc(CC_E, done);
  int sa = e_load(a, 8, 64);
  e_cmprm(sa, b, 8);
  e_jcc(CC_NE, no);
  e_cmpi(sa, 32);
  e_jcc(CC_NE, slow);
  for (int k = 0; k < 4; k++) {
    int x = e_load(a, 24 + 8 * k, 64);
    e_cmprm(x, b, 24 + 8 * k);
    e_jcc(CC_NE, no);
  }
  e_jmp(done);
  emit(I_COLDB);
  e_label(slow);
  Ins *c = e_callsave(rt_label("Rt.baEq"), true);
  arg_reg(c, a);
  arg_reg(c, b);
  e_mov(r, RAX);
  e_jmp(done);
  emit(I_COLDE);
  e_label(no);
  e_li(r, 0);
  e_label(done);
  for (int i = 0; i < 2; i++)
    if (temps[i]) e_release(vs[i], e->args[i]->type);
  return r;
}

// Rt.baPush16/32/64 inline (--regalloc-inline-rt): Rt.baPushLe's fast path (the array unique, with room for
// the w bytes) here; growing or copying by Rt.baPushLe, out of line.
static int lower_bapush_le(Expr *e, int w) {
  char modes[64];
  op_modes(e, modes);
  int vs[2];
  bool temps[2];
  lower_operands(e->args, 2, modes, vs, temps);
  int a = own(vs[0]);
  int slow = new_label(), back = new_label();
  e_cmpm8(a, 0, 1);
  e_jcc(CC_NE, slow);
  int s = e_load(a, 8, 64);
  int t = newv();
  e_mov(t, s);
  e_alui(ALU_ADD, t, w);
  e_cmprm(t, a, 16);
  e_jcc(CC_A, slow);
  e_storex(a, s, 0, vs[1], 8 * w);
  e_store(a, 8, t, 64);
  e_jmp(back);
  emit(I_COLDB);
  e_label(slow);
  Ins *c = e_callsave(rt_label("Rt.baPushLe"), true);
  arg_reg(c, a);
  arg_reg(c, vs[1]);
  arg_imm(c, w);
  e_mov(a, RAX);
  e_jmp(back);
  emit(I_COLDE);
  e_label(back);
  return a;
}

static int lower_call_to(int label, Expr **args, int n, const char *modes, const i64 *extra, int nextra, bool value) {
  int total = n + nextra;
  int vs[64];
  bool temps[64];
  if (total) emit(I_SUBRSP)->imm = 8 * total;
  for (int pass = 0; pass < 2; pass++)
    for (int i = 0; i < n; i++) {
      Expr *a = args[i];
      bool deferred = operand_deferred(a, modes[i]);
      if (deferred != (pass == 1)) continue;
      temps[i] = !deferred && modes[i] == 'b' && ty_is_ptr(a->type);
      if (a->kind == E_INT && a->num <= 0x7fffffff) {
        Ins *s = emit(I_STARGI);
        s->imm = 8 * i;
        s->imm2 = (i64)a->num;
        vs[i] = 0;
        continue;
      }
      int v = deferred ? lower_deferred(a, modes[i]) : lower(a);
      vs[i] = v;
      if (!v && !ty_is_ptr(a->type)) continue; // a Unit: nothing to pass
      Ins *s = emit(I_STARG);
      s->imm = 8 * i;
      s->a = v;
    }
  for (int k = 0; k < nextra; k++) {
    Ins *s = emit(I_STARGI);
    s->imm = 8 * (n + k);
    s->imm2 = extra[k];
  }
  emit(I_CALL)->aux = label;
  int v = 0;
  if (value) {
    v = newv();
    e_mov(v, RAX);
  }
  for (int i = 0; i < n; i++)
    if (temps[i]) e_release(vs[i], args[i]->type);
  if (total) emit(I_ADDRSP)->imm = 8 * total;
  return v;
}

// Borrowed read of an indexable object: a pointer to it, and the index's value (if any). *temp: the pointer
// is a new reference, to release after the read.
static int lower_borrow(Expr *obj, Expr *idx, int *vi, bool *temp) {
  if (expr_is_path(obj)) {
    if (idx) *vi = lower(idx);
    *temp = false;
    return lower_path(obj);
  }
  int o = lower(obj);
  if (idx) *vi = lower(idx);
  *temp = true;
  return o;
}

static int lower_intrin(Expr *e) {
  int which = (int)e->num2, n = e->nargs;
  if (which == IN_PTR) {
    // The address of a heap object, only meaningful while the caller keeps the object alive in a variable.
    Expr *a = e->args[0];
    if (!expr_is_path(a)) fatal("line %d: leanc_ptr needs a variable (the object must outlive the pointer)", e->line);
    return lower_path(a);
  }
  if (which == IN_OFPTR || which == IN_DROPPED) return lower(e->args[0]);
  char modes[16];
  bool temps[16];
  int vs[16];
  op_modes(e, modes);
  lower_operands(e->args, n, modes, vs, temps);
  switch (which) {
  case IN_LOAD8: case IN_LOAD16: case IN_LOAD32: case IN_LOAD64: {
    static const int w[] = {8, 16, 32, 64};
    return e_load(vs[0], 0, w[which - IN_LOAD8]);
  }
  case IN_STORE8: case IN_STORE16: case IN_STORE32: case IN_STORE64: {
    static const int w[] = {8, 16, 32, 64};
    e_store(vs[0], 0, vs[1], w[which - IN_STORE8]);
    return 0;
  }
  case IN_SYSCALL: {
    static const int sysregs[] = {RAX, RDI, RSI, RDX, R10, R8, R9};
    for (int k = 0; k < 7; k++) e_mov(sysregs[k], vs[k]);
    emit(I_SYSCALL);
    int v = newv();
    e_mov(v, RAX);
    return v;
  }
  case IN_RDTSC: {
    emit(I_RDTSC);
    int v = newv();
    e_mov(v, RAX);
    return v;
  }
  case IN_PAUSE: emit(I_PAUSE); return 0;
  case IN_COPY: case IN_FILL:
    e_mov(RDI, vs[0]);
    e_mov(which == IN_COPY ? RSI : RAX, vs[1]);
    e_mov(RCX, vs[2]);
    emit(I_REP)->aux = which == IN_COPY ? 0xA4 : 0xAA;
    return 0;
  case IN_MEMEQ: {
    e_mov(RSI, vs[0]);
    e_mov(RDI, vs[1]);
    e_mov(RCX, vs[2]);
    emit(I_MEMEQ);
    int v = newv();
    e_mov(v, RAX);
    return v;
  }
  case IN_CAS32: case IN_CAS64: case IN_XADD64: case IN_XCHG32: {
    e_mov(RDI, vs[0]);
    e_mov(RAX, vs[1]);
    if (which == IN_CAS32 || which == IN_CAS64) e_mov(RSI, vs[2]);
    emit(I_ATOM)->aux = which;
    int v = newv();
    e_mov(v, RAX);
    return v;
  }
  case IN_MOVE: case IN_SHA256:
    e_mov(RDI, vs[0]);
    e_mov(RSI, vs[1]);
    e_mov(RCX, vs[2]);
    emit(I_BLOB)->aux = which;
    return 0;
  case IN_ZERORUN: case IN_PLAINRUN: {
    e_mov(RSI, vs[0]);
    e_mov(RCX, vs[1]);
    emit(I_BLOB)->aux = which;
    int v = newv();
    e_mov(v, RAX);
    return v;
  }
  case IN_CALL: {
    e_mov(RAX, vs[0]);
    e_mov(RDI, vs[1]);
    e_mov(RSI, vs[2]);
    e_mov(RDX, vs[3]);
    emit(I_MCALL);
    int v = newv();
    e_mov(v, RAX);
    return v;
  }
  }
  fatal("internal: ra: intrinsic %d", which);
}

static int lower_op(Expr *e) {
  int op = (int)e->num, n = e->nargs;
  Type *t = ty_strip(e->type);
  char modes[64];
  bool temps[64];
  int vs[64];
  switch (op) {
  case OP_ADD: case OP_SUB: case OP_MUL: case OP_DIV: case OP_MOD: case OP_AND: case OP_OR: case OP_XOR:
  case OP_SHL: case OP_SHR:
    return lower_arith(e);
  case OP_NOT: {
    int v = own(lower(e->args[0]));
    e_one(I_NOT, v);
    e_trunc(v, ty_bits(t));
    return v;
  }
  case OP_EQ: case OP_NE: case OP_LT: case OP_LE: case OP_GT: case OP_GE: {
    lower_cmp_flags(e);
    Ins *i = emit(I_SETCC);
    i->cc = (signed char)cmp_cc(op);
    i->d = newv();
    return i->d;
  }
  case OP_LNOT: {
    int v = own(lower(e->args[0]));
    e_alui(ALU_XOR, v, 1);
    return v;
  }
  case OP_CONV: {
    int from = ty_bits(e->args[0]->type), to = ty_bits(t);
    int v = lower(e->args[0]);
    if (to < from && (to == 8 || to == 16 || to == 32)) {
      v = own(v);
      e_trunc(v, to);
    }
    return v;
  }
  case OP_CAST: case OP_HOT: return lower(e->args[0]);
  case OP_MULHI: {
    int va, vb;
    lower_two(e->args[0], e->args[1], &va, &vb);
    e_mov(RAX, va);
    emit(I_MULX)->a = vb;
    int v = newv();
    e_mov(v, RDX);
    return v;
  }
  case OP_ARR_GET: case OP_BA_GET: {
    int vi;
    bool temp;
    int o = lower_borrow(e->args[0], e->args[1], &vi, &temp);
    if (emits_check(e)) e_cmprm(vi, o, 8);
    check(e, CC_AE, PANIC_BOUNDS);
    int d;
    if (op == OP_BA_GET) {
      d = e_loadx(o, vi, 0, 8);
    } else {
      d = e_loadx(o, vi, 3, 64);
      if (ty_is_ptr(t)) e_incm(d);
    }
    if (temp) e_release(o, e->args[0]->type);
    return d;
  }
  case OP_ARR_SIZE: case OP_BA_SIZE: case OP_TAG: {
    bool temp;
    int o = lower_borrow(e->args[0], NULL, NULL, &temp);
    int d = e_load(o, 8, 64);
    if (temp) e_release(o, e->args[0]->type);
    return d;
  }
  case OP_OPT_GET: {
    bool temp;
    int o = lower_borrow(e->args[0], NULL, NULL, &temp);
    e_cmpm8(o, 8, 0);
    check(e, CC_E, PANIC_OPTION);
    int d = e_load(o, 16, 64);
    if (ty_is_ptr(t)) e_incm(d);
    if (temp) e_release(o, e->args[0]->type);
    return d;
  }
  case OP_ARR_SET: case OP_BA_SET: {
    bool ba = op == OP_BA_SET;
    Type *et = ba ? ty_u8 : t->elem;
    op_modes(e, modes);
    lower_operands(e->args, 3, modes, vs, temps);
    int a = own(vs[0]);
    e_unique(a, rt_label(ba ? "Rt.baUnique" : "Rt.arrUnique"), ba ? -1 : ty_is_ptr(et));
    e_cmprm(vs[1], a, 8);
    check(e, CC_AE, PANIC_BOUNDS);
    if (ba) {
      e_storex(a, vs[1], 0, vs[2], 8);
    } else {
      int old = ty_is_ptr(et) ? e_loadx(a, vs[1], 3, 64) : 0;
      e_storex(a, vs[1], 3, vs[2], 64);
      if (old) e_release(old, et);
    }
    return a;
  }
  case OP_ARR_PUSH: case OP_BA_PUSH: {
    bool ba = op == OP_BA_PUSH;
    Type *et = ba ? ty_u8 : t->elem;
    op_modes(e, modes);
    lower_operands(e->args, 2, modes, vs, temps);
    int a = own(vs[0]);
    int slow = new_label(), back = new_label();
    e_cmpm8(a, 0, 1);
    e_jcc(CC_NE, slow);
    int s = e_load(a, 8, 64);
    e_cmprm(s, a, 16);
    e_jcc(CC_AE, slow);
    e_storex(a, s, ba ? 0 : 3, vs[1], ba ? 8 : 64);
    e_alui(ALU_ADD, s, 1);
    e_store(a, 8, s, 64);
    e_jmp(back);
    emit(I_COLDB);
    e_label(slow);
    Ins *c = e_callsave(rt_label(ba ? "Rt.baPush" : "Rt.arrPush"), true);
    arg_reg(c, a);
    arg_reg(c, vs[1]);
    arg_imm(c, ty_is_ptr(et));
    e_mov(a, RAX);
    e_jmp(back);
    emit(I_COLDE);
    e_label(back);
    return a;
  }
  case OP_ARR_POP: {
    Type *et = t->elem;
    int a = own(lower(e->args[0]));
    e_unique(a, rt_label("Rt.arrUnique"), ty_is_ptr(et));
    int s = e_load(a, 8, 64);
    int empty = new_label();
    e_test(s);
    e_jcc(CC_E, empty);
    e_alui(ALU_SUB, s, 1);
    e_store(a, 8, s, 64);
    if (ty_is_ptr(et)) e_release(e_loadx(a, s, 3, 64), et);
    e_label(empty);
    return a;
  }
  case OP_ARR_REPLICATE: {
    op_modes(e, modes);
    i64 extra = ty_is_ptr(t->elem);
    if (opt_ra_inline_rt && !extra && e->args[1]->kind == E_INT && e->args[1]->num == 0) {
      // (--regalloc-inline-rt) n zeros: a new array of capacity n (Rt.arrNew), its n words zeroed by rep stosb
      int q = lower_call_to(rt_label("Rt.arrNew"), e->args, 1, modes, NULL, 0, true);
      int c = e_load(q, 16, 64), bytes = newv(), at = newv();
      e_mov(bytes, c);
      e_shi(4, true, bytes, 3);
      e_mov(at, q);
      e_alui(ALU_ADD, at, 24);
      e_mov(RDI, at);
      e_li(RAX, 0);
      e_mov(RCX, bytes);
      emit(I_REP)->aux = 0xAA;
      e_store(q, 8, c, 64);
      return q;
    }
    return lower_call_to(rt_label("Rt.arrReplicate"), e->args, 2, modes, &extra, 1, true);
  }
  case OP_ARR_EMPTY: {
    op_modes(e, modes);
    return lower_call_to(rt_label("Rt.arrNew"), e->args, 1, modes, NULL, 0, true);
  }
  case OP_PANIC: {
    op_modes(e, modes);
    i64 extra = e->line;
    lower_call_to(fn_label(e->fn), e->args, 1, modes, &extra, 1, false);
    if (!has_value(e->type)) return 0;
    int v = newv(); // (never reached: the call stops the program)
    e_li(v, 0);
    return v;
  }
  case OP_BA_LE: {
    int w = (int)e->num2;
    int vi;
    bool temp;
    int o = lower_borrow(e->args[0], e->args[1], &vi, &temp);
    int s = e_load(o, 8, 64);
    int slow = new_label(), back = new_label();
    e_alui(ALU_SUB, s, w);
    e_jcc(CC_B, slow);
    e_cmp(vi, s);
    e_jcc(CC_A, slow);
    Ins *l = emit(I_LOADX);
    int d = newv();
    l->d = d, l->a = o, l->b = vi, l->w = 0, l->imm = 24, l->aux = w == 8 ? 64 : w == 4 ? 32 : 16;
    e_jmp(back);
    emit(I_COLDB);
    e_label(slow);
    Ins *c = e_callsave(rt_label("Rt.baLe"), true);
    arg_reg(c, o);
    arg_reg(c, vi);
    arg_imm(c, w);
    e_mov(d, RAX);
    e_jmp(back);
    emit(I_COLDE);
    e_label(back);
    if (temp) e_release(o, e->args[0]->type);
    return d;
  }
  case OP_BA_PUTLE: {
    int w = (int)e->num2;
    op_modes(e, modes);
    lower_operands(e->args, 3, modes, vs, temps);
    int a = own(vs[0]);
    e_unique(a, rt_label("Rt.baUnique"), -1);
    if (emits_check(e)) {
      int s = e_load(a, 8, 64);
      e_alui(ALU_SUB, s, w);
      check(e, CC_B, PANIC_BOUNDS);
      e_cmp(vs[1], s);
      check(e, CC_A, PANIC_BOUNDS);
    }
    e_storex(a, vs[1], 0, vs[2], w == 8 ? 64 : w == 2 ? 16 : 32);
    return a;
  }
  case OP_RTCALL: {
    static Func *baeq;
    if (opt_ra_inline_eq && !baeq) baeq = elab_find_func("Rt.baEq");
    if (opt_ra_inline_eq && n == 2 && e->fn == baeq) return lower_baeq(e);
    static Func *push16, *push32, *push64;
    if (opt_ra_inline_rt && !push16) {
      push16 = elab_find_func("Rt.baPush16");
      push32 = elab_find_func("Rt.baPush32");
      push64 = elab_find_func("Rt.baPush64");
    }
    if (opt_ra_inline_rt && n == 2 && e->fn && (e->fn == push16 || e->fn == push32 || e->fn == push64))
      return lower_bapush_le(e, e->fn == push16 ? 2 : e->fn == push32 ? 4 : 8);
    op_modes(e, modes);
    return lower_call_to(fn_label(e->fn), e->args, n, modes, NULL, 0, has_value(e->type));
  }
  case OP_INTRIN: return lower_intrin(e);
  }
  fatal("internal: ra: op %d", op);
}

static int lower_ctor(Expr *e) {
  int n = e->nargs;
  if (n == 0) {
    int v = newv();
    e_li(v, tag_addr((int)e->num));
    return v;
  }
  if (n > 60) fatal("line %d: constructors with more than 60 fields are not supported", e->line);
  char modes[64];
  bool temps[64];
  int vs[64];
  op_modes(e, modes);
  lower_operands(e->args, n, modes, vs, temps);
  int d = e_alloc((u32)(16 + 8 * n));
  e_sti(d, 0, 1);
  e_sti(d, 8, (u32)e->num);
  for (int i = 0; i < n; i++)
    if (vs[i] || ty_is_ptr(e->args[i]->type)) e_store(d, 16 + 8 * (i64)i, vs[i], 64);
  return d;
}

static int lower_arrlit(Expr *e) {
  int n = e->nargs;
  if (n > 60) {
    // Long literals are filled in place, in the same order the operand contract prescribes: compound
    // elements first, then plain ones.
    Ins *c = e_callsave(rt_label("Rt.arrNew"), true);
    arg_imm(c, n);
    int a = newv();
    e_mov(a, RAX);
    e_sti(a, 8, (u32)n);
    for (int pass = 0; pass < 2; pass++)
      for (int i = 0; i < n; i++) {
        if (operand_deferred(e->args[i], 'o') != (pass == 1)) continue;
        int v = pass ? lower_deferred(e->args[i], 'o') : lower(e->args[i]);
        e_store(a, 24 + 8 * (i64)i, v, 64);
      }
    return a;
  }
  char modes[64];
  bool temps[64];
  int vs[64];
  op_modes(e, modes);
  lower_operands(e->args, n, modes, vs, temps);
  Ins *c = e_callsave(rt_label("Rt.arrNew"), true);
  arg_imm(c, n);
  int a = newv();
  e_mov(a, RAX);
  e_sti(a, 8, (u32)n);
  for (int i = 0; i < n; i++) e_store(a, 24 + 8 * (i64)i, vs[i], 64);
  return a;
}

static int lower_update(Expr *e) {
  int n = e->nargs;
  Type *t = ty_strip(e->type);
  int nf = ty_ctor_nfields(t, 0);
  if (nf > 64) fatal("line %d: structure update on a structure with more than 64 fields", e->line);
  Expr *ops[64];
  char modes[64];
  bool temps[64];
  int vs[64];
  for (int i = 0; i < n; i++) ops[i] = e->args[i], modes[i] = 'o';
  ops[n] = e->a;
  modes[n] = 'o';
  lower_operands(ops, n + 1, modes, vs, temps);
  int b = own(vs[n]);
  u64 mask = 0;
  for (int i = 0; i < nf; i++)
    if (ty_is_ptr(ty_ctor_field(t, 0, i))) mask |= 1ull << i;
  e_cmpm8(b, 0, 1);
  int cold = new_label(), back = new_label();
  e_jcc(CC_NE, cold);
  e_jmp(back);
  emit(I_COLDB);
  e_label(cold);
  int m = newv();
  e_li(m, mask);
  Ins *c = e_callsave(rt_label("Rt.objUnique"), true);
  arg_reg(c, b);
  arg_imm(c, nf);
  arg_reg(c, m);
  e_mov(b, RAX);
  e_jmp(back);
  emit(I_COLDE);
  e_label(back);
  int olds[64];
  for (int i = 0; i < n; i++) {
    i64 off = 16 + 8 * (i64)e->fields[i];
    olds[i] = ty_is_ptr(e->args[i]->type) ? e_load(b, off, 64) : 0;
    e_store(b, off, vs[i], 64);
  }
  for (int i = 0; i < n; i++)
    if (olds[i]) e_release(olds[i], e->args[i]->type);
  return b;
}

// --------------------------------------------------------------- matching
static int pat_load(int root, int *path, int depth) {
  int r = root;
  for (int i = 0; i < depth; i++) r = e_load(r, 16 + 8 * path[i], 64);
  return r;
}

static void pat_test(Pat *p, int root, int *path, int depth, int fail) {
  if (p->kind == P_INT) {
    int v = pat_load(root, path, depth);
    if (p->num <= 0x7fffffff) {
      e_cmpi(v, (i64)p->num);
    } else {
      int c = newv();
      e_li(c, p->num);
      e_cmp(v, c);
    }
    e_jcc(CC_NE, fail);
  } else if (p->kind == P_CTOR) {
    if (ty_nctors(p->type) > 1) {
      e_cmpm8(pat_load(root, path, depth), 8, (int)p->num);
      e_jcc(CC_NE, fail);
    }
    for (int i = 0; i < p->nsub; i++) {
      path[depth] = i;
      pat_test(p->sub[i], root, path, depth + 1, fail);
    }
  }
}

static void pat_bind(Pat *p, int root, int *path, int depth) {
  if (p->kind == P_VAR) {
    int v = pat_load(root, path, depth);
    if (ty_is_ptr(p->type)) e_incm(v);
    int x = vreg_of(p->var);
    if (x) e_mov(x, v);
    scope_push(p->var);
  } else if (p->kind == P_CTOR) {
    for (int i = 0; i < p->nsub; i++) {
      path[depth] = i;
      pat_bind(p->sub[i], root, path, depth + 1);
    }
  }
}

// A constructor pattern whose fields are all bound directly takes the fields out of a uniquely referenced
// scrutinee instead of copying them (as gen.c does).
static bool pat_can_steal(Pat *p) {
  if (p->kind != P_CTOR || p->nsub == 0) return false;
  for (int i = 0; i < p->nsub; i++) {
    Pat *s = p->sub[i];
    if (s->kind == P_VAR) continue;
    if (s->kind == P_WILD && !ty_is_ptr(s->type)) continue;
    return false;
  }
  return true;
}

static int lower_match(Expr *e) {
  int end = new_label();
  int path[32];
  int r = has_value(e->type) ? newv() : 0;
  for (int a = 0; a < e->narms; a++) {
    Arm *arm = &e->arms[a];
    int next = new_label();
    int depth = nrscope;
    for (int i = 0; i < arm->npats; i++) pat_test(arm->pats[i], vreg_of(e->args[i]->var), path, 0, next);
    for (int i = 0; i < arm->npats; i++) {
      Pat *p = arm->pats[i];
      Var *root = e->args[i]->var;
      int rv = vreg_of(root);
      if (pat_can_steal(p)) {
        root->moved = true;
        int shared = new_label(), bound = new_label();
        e_cmpm8(rv, 0, 1);
        e_jcc(CC_NE, shared);
        for (int k = 0; k < p->nsub; k++)
          if (p->sub[k]->kind == P_VAR) {
            int f = e_load(rv, 16 + 8 * k, 64);
            int x = vreg_of(p->sub[k]->var);
            if (x) e_mov(x, f);
          }
        e_free(rv, (u32)(16 + 8 * p->nsub));
        e_li(rv, 0);
        e_jmp(bound);
        e_label(shared);
        for (int k = 0; k < p->nsub; k++)
          if (p->sub[k]->kind == P_VAR) {
            int f = e_load(rv, 16 + 8 * k, 64);
            if (ty_is_ptr(p->sub[k]->type)) e_incm(f);
            int x = vreg_of(p->sub[k]->var);
            if (x) e_mov(x, f);
          }
        e_label(bound);
        for (int k = 0; k < p->nsub; k++)
          if (p->sub[k]->kind == P_VAR) scope_push(p->sub[k]->var);
      } else {
        pat_bind(p, rv, path, 0);
      }
    }
    int v = lower(arm->body);
    if (r && v) e_mov(r, v);
    scope_pop_to(depth);
    e_jmp(end);
    e_label(next);
  }
  check(e, -1, PANIC_MATCH);
  e_label(end);
  return r;
}

// `x := x.set! i v` (or a wider store), the last use of the old x: stored in place when nobody else holds the
// array, as gen.c does.
static bool lower_assign_inplace(Expr *e) {
  Expr *u = e->a;
  if (!(u->kind == E_OP && (u->num == OP_ARR_SET || u->num == OP_BA_SET || u->num == OP_BA_PUTLE) &&
        u->args[0]->kind == E_LOCAL && u->args[0]->var == e->var && u->args[0]->move &&
        !(u->num == OP_ARR_SET && ty_is_ptr(ty_strip(u->type)->elem))))
    return false;
  bool ba = u->num != OP_ARR_SET;
  int w = u->num == OP_BA_PUTLE ? (int)u->num2 : u->num == OP_BA_SET ? 1 : 8;
  Expr *idx = u->args[1], *val = u->args[2];
  int vi, vv;
  if (is_simple(idx)) {
    vv = lower(val);
    vi = lower(idx);
  } else {
    vi = lower(idx);
    if (idx->kind == E_LOCAL && var_mut[idx->var->id]) vi = own(vi);
    vv = lower(val);
  }
  int x = vreg_of(e->var);
  e_unique(x, rt_label(ba ? "Rt.baUnique" : "Rt.arrUnique"), ba ? -1 : 0);
  if (w == 1 || !ba) {
    e_cmprm(vi, x, 8);
    check(u, CC_AE, PANIC_BOUNDS);
  } else if (emits_check(u)) {
    int s = e_load(x, 8, 64);
    e_alui(ALU_SUB, s, w);
    check(u, CC_B, PANIC_BOUNDS);
    e_cmp(vi, s);
    check(u, CC_A, PANIC_BOUNDS);
  }
  if (!ba) e_storex(x, vi, 3, vv, 64);
  else e_storex(x, vi, 0, vv, w == 1 ? 8 : w == 2 ? 16 : w == 8 ? 64 : 32);
  return true;
}

static int lower(Expr *e) {
  switch (e->kind) {
  case E_INT: {
    int v = newv();
    e_li(v, e->num);
    return v;
  }
  case E_UNIT: return 0;
  case E_STR: {
    int v = newv();
    e_li(v, str_addr((int)e->num));
    return v;
  }
  case E_LOCAL: {
    int x = vreg_of(e->var);
    if (!x || !ty_is_ptr(e->type)) return x;
    if (e->move) { // the value leaves the variable, which keeps 0 (its release at the end then does nothing)
      int t = newv();
      e_mov(t, x);
      e_li(x, 0);
      return t;
    }
    e_incm(x);
    return x;
  }
  case E_GLOBAL: {
    int v = lower_path(e);
    if (ty_is_ptr(e->type)) e_incm(v);
    return v;
  }
  case E_CALL: {
    if (e->nargs > 60) fatal("line %d: too many arguments", e->line);
    char modes[64];
    op_modes(e, modes);
    return lower_call_to(fn_label(e->fn), e->args, e->nargs, modes, NULL, 0, has_value(e->type));
  }
  case E_OP: return lower_op(e);
  case E_CTOR: return lower_ctor(e);
  case E_ARRLIT: return lower_arrlit(e);
  case E_PROJ: {
    i64 off = 16 + 8 * (i64)e->num;
    if (expr_is_path(e->a)) {
      int d = e_load(lower_path(e->a), off, 64);
      if (ty_is_ptr(e->type)) e_incm(d);
      return d;
    }
    int o = lower(e->a);
    int d = e_load(o, off, 64);
    if (ty_is_ptr(e->type)) e_incm(d);
    e_release(o, e->a->type);
    return d;
  }
  case E_UPDATE: return lower_update(e);
  case E_IF: {
    int r = has_value(e->type) ? newv() : 0;
    int els = new_label(), end = new_label();
    lower_branch(e->a, els, false);
    int v = lower(e->b);
    if (r && v) e_mov(r, v);
    if (e->c->kind == E_UNIT) {
      e_label(els);
      return r;
    }
    e_jmp(end);
    e_label(els);
    v = lower(e->c);
    if (r && v) e_mov(r, v);
    e_label(end);
    return r;
  }
  case E_LET: {
    int v = lower(e->a);
    int x = vreg_of(e->var);
    if (x && v) e_mov(x, v);
    int depth = nrscope;
    scope_push(e->var);
    int r = lower(e->b);
    if (nrscope > depth && r && is_varv(r)) { // (a variable's register is not the value once its scope ends)
      int t = newv();
      e_mov(t, r);
      r = t;
    }
    scope_pop_to(depth);
    return r;
  }
  case E_SEQ: {
    int v = 0;
    for (int i = 0; i < e->nargs; i++) {
      v = lower(e->args[i]);
      if (i < e->nargs - 1 && ty_is_ptr(e->args[i]->type) && v) e_release(v, e->args[i]->type);
    }
    return v;
  }
  case E_ASSIGN: {
    if (lower_assign_inplace(e)) return 0;
    int v = lower(e->a);
    int x = vreg_of(e->var);
    if (!x || !v) return 0;
    if (ty_is_ptr(e->var->type)) {
      int o = newv();
      e_mov(o, x);
      e_mov(x, v);
      int skip = 0;
      if (e->var->moved) {
        skip = new_label();
        e_test(o);
        e_jcc(CC_E, skip);
      }
      e_release(o, e->var->type);
      if (skip) e_label(skip);
    } else {
      e_mov(x, v);
    }
    return 0;
  }
  case E_LOOP: {
    RLoop l = {new_label(), new_label(), nrscope, rloop};
    int head = new_label();
    e_label(head);
    if (e->a) lower_branch(e->a, l.brk, false);
    rloop = &l;
    lower(e->b);
    rloop = l.up;
    e_label(l.cont);
    if (e->c) lower(e->c);
    e_jmp(head);
    e_label(l.brk);
    return 0;
  }
  case E_BREAK:
    cleanup_to(rloop->depth);
    e_jmp(rloop->brk);
    return 0;
  case E_CONTINUE:
    cleanup_to(rloop->depth);
    e_jmp(rloop->cont);
    return 0;
  case E_RETURN: {
    int v = lower(e->a);
    int depth = 0;
    int k = nrblocks - 1;
    while (k >= 0 && rblocks[k].e != e->block) k--;
    if (k < 0) fatal("internal: ra: return target not found");
    depth = rblocks[k].depth;
    if (e->block->depth && v) e_mov(e->block->depth, v);
    cleanup_to(depth);
    e_jmp(e->block->label);
    return 0;
  }
  case E_BLOCK: {
    RLoop *save = rloop;
    rloop = NULL;
    if (nrblocks == 512) fatal("blocks nested too deep");
    rblocks[nrblocks].e = e;
    rblocks[nrblocks++].depth = nrscope;
    e->label = new_label();
    e->depth = has_value(e->type) ? newv() : 0;
    int v = lower(e->a);
    if (e->depth && v) e_mov(e->depth, v);
    e_label(e->label);
    nrblocks--;
    rloop = save;
    return e->depth;
  }
  case E_MATCH: return lower_match(e);
  }
  fatal("internal: ra: node %d", e->kind);
}

// ------------------------------------------------------------------ support
// Whether this backend compiles the function: all but the operations on vector registers and the machine-code
// routines of the curves (gen.c's, for now).
static bool supported(Expr *e) {
  if (!e) return true;
  if (e->kind == E_OP) {
    switch (e->num) {
    case OP_VEC: case OP_CPU: case OP_FIELD6: case OP_FE25519: case OP_POINT: return false;
    }
  }
  if (e->kind == E_CALL && (e->nargs > 60 || !e->fn)) return false;
  if (!supported(e->a) || !supported(e->b) || !supported(e->c)) return false;
  for (int i = 0; i < e->nargs; i++)
    if (!supported(e->args[i])) return false;
  for (int i = 0; i < e->narms; i++)
    if (!supported(e->arms[i].body)) return false;
  return true;
}

bool ra_supports(Func *f) { return f->body && supported(f->body); }

static void mark_assigned(Expr *e) {
  if (!e) return;
  if (e->kind == E_ASSIGN && e->var) var_mut[e->var->id] = true;
  mark_assigned(e->a);
  mark_assigned(e->b);
  mark_assigned(e->c);
  for (int i = 0; i < e->nargs; i++) mark_assigned(e->args[i]);
  for (int i = 0; i < e->narms; i++) mark_assigned(e->arms[i].body);
}

// ------------------------------------------------------------------ liveness
// Positions: instruction k reads at 2k and writes at 2k+1. A register's interval runs from its first
// position to its last (one range: the holes are not kept yet).
typedef struct {
  int start, end;
  int reg;      // the machine register given, or -1 (spilled)
  int hint;     // a register that would make a move go away
  bool nospill; // a spill temporary's: short, and must get a register
} Interval;

static Interval *iv;
static i64 *spill_disp; // virtual register -> its frame slot, rbp-relative (0: none)
static int nslots_ra;   // frame slots: the kept registers' and the spills'

typedef struct {
  int first, last; // instruction range
  int succ[2], nsucc;
  u64 *in, *out, *use, *def;
} Block;

static void set_bit(u64 *s, int v) { s[v >> 6] |= 1ull << (v & 63); }
static bool get_bit(u64 *s, int v) { return (s[v >> 6] >> (v & 63)) & 1; }

// fixed[r]: the positions at which machine register r holds a value or is clobbered, as ranges
typedef struct {
  int s, e;
} Range;
static Range *fixed[NPHYS];
static int nfixed[NPHYS], capfixed[NPHYS];

static void fixed_add(int r, int s, int e) {
  if (nfixed[r] == capfixed[r]) {
    int cap = capfixed[r] ? capfixed[r] * 2 : 64;
    Range *n = xalloc(sizeof(Range) * (u64)cap);
    memcpy(n, fixed[r], sizeof(Range) * (u64)nfixed[r]);
    fixed[r] = n;
    capfixed[r] = cap;
  }
  fixed[r][nfixed[r]++] = (Range){s, e};
}
static bool fixed_conflict(int r, int s, int e) {
  for (int k = 0; k < nfixed[r]; k++)
    if (fixed[r][k].s <= e && s <= fixed[r][k].e) return true;
  return false;
}

// (--regalloc-holes) vr[v]: the ranges of positions where virtual register v is live, in order, disjoint
// (neighbours merged); the interval [start, end] is their hull.
static Range **vr;
static int *nvr, *capvr;

static void range_add(int v, int s, int e) {
  if (nvr[v] && vr[v][nvr[v] - 1].e + 1 >= s) {
    if (e > vr[v][nvr[v] - 1].e) vr[v][nvr[v] - 1].e = e;
    return;
  }
  if (nvr[v] == capvr[v]) {
    int cap = capvr[v] ? capvr[v] * 2 : 4;
    Range *n = xalloc(sizeof(Range) * (u64)cap);
    if (nvr[v]) memcpy(n, vr[v], sizeof(Range) * (u64)nvr[v]);
    vr[v] = n;
    capvr[v] = cap;
  }
  vr[v][nvr[v]++] = (Range){s, e};
}

// Whether two lists of ranges meet: a in order of start (they may overlap), b in order and disjoint.
static bool ranges_meet(const Range *a, int na, const Range *b, int nb) {
  int j = 0;
  for (int i = 0; i < na; i++) {
    while (j < nb && b[j].e < a[i].s) j++;
    if (j == nb) return false;
    if (b[j].s <= a[i].e) return true;
  }
  return false;
}

static void sort_fixed(int r) {
  // (a merge sort by start, bottom up)
  int n = nfixed[r];
  if (n < 2) return;
  Range *a = fixed[r], *t = xalloc(sizeof(Range) * (u64)n);
  for (int w = 1; w < n; w *= 2) {
    for (int lo = 0; lo < n; lo += 2 * w) {
      int mid = lo + w < n ? lo + w : n, hi = lo + 2 * w < n ? lo + 2 * w : n, i = lo, j = mid, k = lo;
      while (i < mid && j < hi) t[k++] = a[j].s < a[i].s ? a[j++] : a[i++];
      while (i < mid) t[k++] = a[i++];
      while (j < hi) t[k++] = a[j++];
    }
    memcpy(a, t, sizeof(Range) * (u64)n);
  }
}

// Whether machine register r is held or clobbered anywhere virtual register v is live (fixed[r] sorted).
static bool fixed_meets(int r, int v) {
  // fixed[r] may overlap itself: walk v's ranges against it the other way round
  return ranges_meet(fixed[r], nfixed[r], vr[v], nvr[v]);
}

static bool is_terminator(Ins *i) { return i->op == I_JMP || i->op == I_RET || (i->op == I_PANIC && i->cc < 0); }

static void liveness(void) {
  // blocks: a label starts one, a jump or a terminator ends one
  int nb = 0;
  int *block_of_label_ins = xalloc(sizeof(int) * (u64)(nins + 1));
  Block *bl = xalloc(sizeof(Block) * (u64)(nins + 1));
  for (int k = 0; k < nins; k++) {
    if (k == 0 || ins[k].op == I_LABEL || ins[k - 1].op == I_JMP || ins[k - 1].op == I_JCC || is_terminator(&ins[k - 1])) {
      if (nb) bl[nb - 1].last = k - 1;
      bl[nb].first = k;
      nb++;
    }
    block_of_label_ins[k] = nb - 1;
  }
  if (nb) bl[nb - 1].last = nins - 1;
  // label -> block
  int lmin = 1 << 30, lmax = 0;
  for (int k = 0; k < nins; k++)
    if (ins[k].op == I_LABEL) {
      if (ins[k].aux < lmin) lmin = ins[k].aux;
      if (ins[k].aux > lmax) lmax = ins[k].aux;
    }
  int *lblock = lmax >= lmin ? xalloc(sizeof(int) * (u64)(lmax - lmin + 1)) : NULL;
  for (int k = 0; k < nins; k++)
    if (ins[k].op == I_LABEL) lblock[ins[k].aux - lmin] = block_of_label_ins[k];
  for (int b = 0; b < nb; b++) {
    Ins *t = &ins[bl[b].last];
    bl[b].nsucc = 0;
    if (t->op == I_JMP || t->op == I_JCC) {
      if (t->aux < lmin || t->aux > lmax) fatal("internal: ra: jump to a label outside the function");
      bl[b].succ[bl[b].nsucc++] = lblock[t->aux - lmin];
    }
    if (!is_terminator(t) && b + 1 < nb) bl[b].succ[bl[b].nsucc++] = b + 1;
  }
  int words = (nvregs + 63) / 64;
  for (int b = 0; b < nb; b++) {
    bl[b].in = xalloc(8 * (u64)words);
    bl[b].out = xalloc(8 * (u64)words);
    bl[b].use = xalloc(8 * (u64)words);
    bl[b].def = xalloc(8 * (u64)words);
    for (int k = bl[b].first; k <= bl[b].last; k++) {
      int r[8], n = ins_uses(&ins[k], r);
      for (int j = 0; j < n; j++)
        if (r[j] >= NPHYS && !get_bit(bl[b].def, r[j])) set_bit(bl[b].use, r[j]);
      n = ins_defs(&ins[k], r);
      for (int j = 0; j < n; j++)
        if (r[j] >= NPHYS) set_bit(bl[b].def, r[j]);
    }
  }
  for (bool changed = true; changed;) {
    changed = false;
    for (int b = nb - 1; b >= 0; b--) {
      for (int s = 0; s < bl[b].nsucc; s++) {
        u64 *si = bl[bl[b].succ[s]].in;
        for (int w = 0; w < words; w++) bl[b].out[w] |= si[w];
      }
      for (int w = 0; w < words; w++) {
        u64 n = bl[b].use[w] | (bl[b].out[w] & ~bl[b].def[w]);
        if (n != bl[b].in[w]) bl[b].in[w] = n, changed = true;
      }
    }
  }
  for (int v = 0; v < nvregs; v++) iv[v].start = 1 << 30, iv[v].end = -1;
  for (int b = 0; b < nb; b++) {
    int s = 2 * bl[b].first, e = 2 * bl[b].last + 1;
    for (int v = NPHYS; v < nvregs; v++) {
      if (get_bit(bl[b].in, v)) {
        if (s < iv[v].start) iv[v].start = s;
        if (s > iv[v].end) iv[v].end = s;
      }
      if (get_bit(bl[b].out, v)) {
        if (e > iv[v].end) iv[v].end = e;
        if (e < iv[v].start) iv[v].start = e;
      }
    }
  }
  for (int k = 0; k < nins; k++) {
    int r[8], n = ins_uses(&ins[k], r);
    for (int j = 0; j < n; j++) {
      Interval *x = &iv[r[j]];
      if (2 * k < x->start) x->start = 2 * k;
      if (2 * k > x->end) x->end = 2 * k;
    }
    n = ins_defs(&ins[k], r);
    for (int j = 0; j < n; j++) {
      Interval *x = &iv[r[j]];
      if (2 * k + 1 < x->start) x->start = 2 * k + 1;
      if (2 * k + 1 > x->end) x->end = 2 * k + 1;
    }
  }
  if (opt_ra_holes) {
    // each block: live through it if live in and out; else from its entry (live in) or the first read or write
    // here, to its exit (live out) or the last read or write here
    vr = xalloc(sizeof(Range *) * (u64)(nvregs + 1));
    nvr = xalloc(sizeof(int) * (u64)(nvregs + 1));
    capvr = xalloc(sizeof(int) * (u64)(nvregs + 1));
    int *first = xalloc(sizeof(int) * (u64)(nvregs + 1)), *last = xalloc(sizeof(int) * (u64)(nvregs + 1));
    int *mark = xalloc(sizeof(int) * (u64)(nvregs + 1)), *touched = xalloc(sizeof(int) * (u64)(nvregs + 1));
    for (int v = 0; v < nvregs; v++) mark[v] = -1;
    for (int b = 0; b < nb; b++) {
      int nt = 0;
      for (int k = bl[b].first; k <= bl[b].last; k++) {
        int r[8], n = ins_uses(&ins[k], r);
        for (int pass = 0; pass < 2; pass++) {
          int pos = 2 * k + pass;
          for (int j = 0; j < n; j++) {
            int v = r[j];
            if (v < NPHYS) continue;
            if (mark[v] != b) mark[v] = b, first[v] = last[v] = pos, touched[nt++] = v;
            else {
              if (pos < first[v]) first[v] = pos;
              if (pos > last[v]) last[v] = pos;
            }
          }
          if (pass == 0) n = ins_defs(&ins[k], r);
        }
      }
      for (int w = 0; w < words; w++) {
        u64 bits = bl[b].in[w] | bl[b].out[w];
        while (bits) {
          int v = w * 64 + __builtin_ctzll(bits);
          bits &= bits - 1;
          if (v >= NPHYS && v < nvregs && mark[v] != b) mark[v] = b, first[v] = last[v] = -1, touched[nt++] = v;
        }
      }
      int s = 2 * bl[b].first, e = 2 * bl[b].last + 1;
      for (int t = 0; t < nt; t++) {
        int v = touched[t];
        int lo = get_bit(bl[b].in, v) || first[v] < 0 ? s : first[v];
        int hi = get_bit(bl[b].out, v) || last[v] < 0 ? e : last[v];
        range_add(v, lo, hi);
      }
    }
  }
  // machine registers: within a block, from each write to the reads that follow it; clobbers at the read point
  for (int r = 0; r < NPHYS; r++) nfixed[r] = 0;
  int open[NPHYS];
  for (int r = 0; r < NPHYS; r++) open[r] = -1;
  for (int k = 0; k < nins; k++) {
    if (ins[k].op == I_LABEL)
      for (int r = 0; r < NPHYS; r++) open[r] = -1;
    int r[8], n = ins_uses(&ins[k], r);
    for (int j = 0; j < n; j++)
      if (r[j] < NPHYS) {
        if (open[r[j]] < 0)
          fatal("internal: ra: machine register %d read before it is written (%s, instruction %d of %d: op %d)", r[j],
                cur_fn->name, k, nins, ins[k].op);
        fixed_add(r[j], open[r[j]], 2 * k);
      }
    u32 c = ins_clobbers(&ins[k]);
    for (int q = 0; q < NPHYS; q++)
      if (c >> q & 1) fixed_add(q, 2 * k, 2 * k);
    n = ins_defs(&ins[k], r);
    for (int j = 0; j < n; j++)
      if (r[j] < NPHYS) {
        open[r[j]] = 2 * k + 1;
        fixed_add(r[j], 2 * k + 1, 2 * k + 1);
      }
  }
  if (opt_ra_holes)
    for (int r = 0; r < NPHYS; r++) sort_fixed(r);
}

// ----------------------------------------------------------- linear scan
// Registers in the order they are handed out: those a callee may clobber first (no saving), then rbx and
// r12-r15, which the function saves in its prologue when it uses them.
static const int pool[] = {RCX, RDX, RSI, RDI, R8, R9, R10, R11, RAX, RBX, R12, R13, R14, R15};
enum { NPOOL = 14 };

static int *order;

static void sort_by_start(int n) {
  // insertion of a merge sort: stable, by start
  int *tmp = xalloc(sizeof(int) * (u64)(n + 1));
  for (int width = 1; width < n; width *= 2) {
    for (int lo = 0; lo < n; lo += 2 * width) {
      int mid = lo + width < n ? lo + width : n, hi = lo + 2 * width < n ? lo + 2 * width : n;
      int i = lo, j = mid, k = lo;
      while (i < mid && j < hi) tmp[k++] = iv[order[j]].start < iv[order[i]].start ? order[j++] : order[i++];
      while (i < mid) tmp[k++] = order[i++];
      while (j < hi) tmp[k++] = order[j++];
    }
    memcpy(order, tmp, sizeof(int) * (u64)n);
  }
}

// (--regalloc-spill-weight) density[v]: how much register v is used per position of its interval, each read
// and write counting 8 times more for every loop around it (up to 4: a jump back to an earlier label makes one).
static u64 *density;
static void spill_weights(void) {
  density = xalloc(sizeof(u64) * (u64)(nvregs + 1));
  int maxl = 0;
  for (int k = 0; k < nins; k++)
    if (ins[k].op == I_LABEL && ins[k].aux > maxl) maxl = ins[k].aux;
  int *at = xalloc(sizeof(int) * (u64)(maxl + 1));
  for (int l = 0; l <= maxl; l++) at[l] = -1;
  for (int k = 0; k < nins; k++)
    if (ins[k].op == I_LABEL) at[ins[k].aux] = k;
  int *depth = xalloc(sizeof(int) * (u64)(nins + 2));
  for (int k = 0; k < nins; k++)
    if ((ins[k].op == I_JMP || ins[k].op == I_JCC) && ins[k].aux >= 0 && ins[k].aux <= maxl) {
      int t = at[ins[k].aux];
      if (t >= 0 && t <= k) depth[t]++, depth[k + 1]--;
    }
  for (int k = 1; k <= nins; k++) depth[k] += depth[k - 1];
  for (int k = 0; k < nins; k++) {
    u64 w = 1024;
    for (int d = 0; d < depth[k] && d < 4; d++) w *= 8;
    int r[8], n = ins_uses(&ins[k], r);
    for (int j = 0; j < n; j++)
      if (r[j] >= NPHYS) density[r[j]] += w;
    n = ins_defs(&ins[k], r);
    for (int j = 0; j < n; j++)
      if (r[j] >= NPHYS) density[r[j]] += w;
  }
  for (int v = NPHYS; v < nvregs; v++)
    if (iv[v].end >= iv[v].start) {
      u64 len = (u64)(iv[v].end - iv[v].start + 2);
      if (opt_ra_holes) { // (with holes) only where it is live
        len = 1;
        for (int g = 0; g < nvr[v]; g++) len += (u64)(vr[v][g].e - vr[v][g].s + 1);
      }
      density[v] /= len;
    }
}

// (--regalloc-holes) The scan with intervals that have holes: a register can go to an interval whose ranges
// miss those of every interval holding it. When none can, the registers whose holders this one meets cost the
// sum of their densities; spill this one or the holders of the cheapest.
static bool scan_holes(const int *ord, int n) {
  int *act = xalloc(sizeof(int) * (u64)(n + 1)), nact = 0; // assigned and not yet expired, any register
  bool ok = true;
  for (int q = 0; q < n; q++) {
    int v = ord[q];
    Interval *x = &iv[v];
    for (int k = 0; k < nact;) {
      if (iv[act[k]].end < x->start || iv[act[k]].reg < 0) act[k] = act[--nact];
      else k++;
    }
    // meets[r]: whether a holder of r meets x; cost[r]: their densities; pinned[r]: one of them cannot spill
    bool meets[NPHYS] = {false}, pinned[NPHYS] = {false};
    u64 cost[NPHYS] = {0};
    for (int k = 0; k < nact; k++) {
      int y = act[k], r = iv[y].reg;
      if (iv[y].start > x->end || !ranges_meet(vr[y], nvr[y], vr[v], nvr[v])) continue;
      meets[r] = true;
      cost[r] += density[y];
      if (iv[y].nospill) pinned[r] = true;
    }
    int want = x->hint >= NPHYS ? iv[x->hint - NPHYS].reg : x->hint;
    int got = -1;
    if (want >= 0 && want < NPHYS && want != RSP && want != RBP && !meets[want] && !fixed_meets(want, v)) got = want;
    for (int k = 0; got < 0 && k < NPOOL; k++) {
      int r = pool[k];
      if (!meets[r] && !fixed_meets(r, v)) got = r;
    }
    if (got < 0) {
      int best = -1;
      for (int k = 0; k < NPOOL; k++) {
        int r = pool[k];
        if (!meets[r] || pinned[r] || fixed_meets(r, v)) continue;
        if (best < 0 || cost[r] < cost[best]) best = r;
      }
      if (best >= 0 && (x->nospill || cost[best] < density[v])) {
        for (int k = 0; k < nact; k++) {
          int y = act[k];
          if (iv[y].reg == best && iv[y].start <= x->end && ranges_meet(vr[y], nvr[y], vr[v], nvr[v])) iv[y].reg = -1;
        }
        got = best;
        ok = false;
      } else {
        if (x->nospill) fatal("internal: ra: no register for a spill temporary");
        x->reg = -1;
        ok = false;
        continue;
      }
    }
    x->reg = got;
    act[nact++] = v;
  }
  return ok;
}

// Returns whether every interval got a register; the others are marked spilled (reg -1).
static bool scan(void) {
  int n = 0;
  order = xalloc(sizeof(int) * (u64)(nvregs + 1));
  for (int v = NPHYS; v < nvregs; v++) {
    iv[v].reg = -2;
    if (iv[v].end >= 0 && !spill_disp[v]) order[n++] = v;
  }
  sort_by_start(n);
  // hints: a move's two sides
  for (int k = 0; k < nins; k++)
    if (ins[k].op == I_MOV) {
      int d = ins[k].d, a = ins[k].a;
      if (d >= NPHYS && a < NPHYS) iv[d].hint = a;
      else if (a >= NPHYS && d < NPHYS) iv[a].hint = d;
      else if (d >= NPHYS && a >= NPHYS) iv[d].hint = NPHYS + a; // whatever a gets
    }
  int active[NPHYS], nactive = 0; // virtual registers holding a machine register, by register
  int holder[NPHYS];
  for (int r = 0; r < NPHYS; r++) holder[r] = 0;
  bool ok = true;
  if (opt_ra_spill_weight) spill_weights();
  if (opt_ra_holes) return scan_holes(order, n);
  for (int q = 0; q < n; q++) {
    int v = order[q];
    Interval *x = &iv[v];
    // expire
    for (int k = 0; k < nactive;) {
      if (iv[active[k]].end < x->start) {
        holder[iv[active[k]].reg] = 0;
        active[k] = active[--nactive];
      } else {
        k++;
      }
    }
    int want = x->hint >= NPHYS ? iv[x->hint - NPHYS].reg : x->hint;
    int got = -1;
    if (want >= 0 && want < NPHYS && want != RSP && want != RBP && !holder[want] && !fixed_conflict(want, x->start, x->end))
      got = want;
    for (int k = 0; got < 0 && k < NPOOL; k++) {
      int r = pool[k];
      if (!holder[r] && !fixed_conflict(r, x->start, x->end)) got = r;
    }
    if (got < 0) {
      // spill whichever of the active ones (whose register this interval could use) ends last, if it ends
      // after this one; otherwise this one
      int best = -1;
      for (int k = 0; k < nactive; k++) {
        Interval *y = &iv[active[k]];
        if (y->nospill || fixed_conflict(y->reg, x->start, x->end)) continue;
        if (opt_ra_spill_weight ? best < 0 || density[active[k]] < density[active[best]]
                                : best < 0 || y->end > iv[active[best]].end)
          best = k;
      }
      bool evict = best >= 0 && (x->nospill || (opt_ra_spill_weight ? density[active[best]] < density[v]
                                                                      : iv[active[best]].end > x->end));
      if (evict) {
        int w = active[best];
        got = iv[w].reg;
        iv[w].reg = -1;
        active[best] = active[--nactive];
        ok = false;
      } else {
        if (x->nospill) fatal("internal: ra: no register for a spill temporary");
        x->reg = -1;
        ok = false;
        continue;
      }
    }
    x->reg = got;
    holder[got] = v;
    active[nactive++] = v;
  }
  return ok;
}

// Gives every spilled register a frame slot (a parameter keeps its own), and rewrites the code to load it
// before each read and store it after each write, through a short temporary of its own.
static int first_tmp; // virtual registers from here on are spill temporaries
static int *param_of; // virtual register -> 1 + parameter index (its value is the parameter's slot), or 0

static void rewrite_spills(void) {
  for (int v = NPHYS; v < nvregs; v++)
    if (iv[v].reg == -1 && !spill_disp[v]) {
      if (param_of[v]) spill_disp[v] = 16 + 8 * (i64)(param_of[v] - 1);
      else spill_disp[v] = -8 * (i64)(++nslots_ra);
    }
  Ins *old = ins;
  int nold = nins;
  ins = NULL;
  nins = capins = 0;
  for (int k = 0; k < nold; k++) {
    Ins i = old[k];
    // a parameter loaded into its own slot: nothing to do
    if (i.op == I_LDPARAM && spill_disp[i.d]) continue;
    // moves to or from a slot are loads and stores
    if (i.op == I_MOV && i.d >= NPHYS && spill_disp[i.d] && !(i.a >= NPHYS && spill_disp[i.a])) {
      Ins *s = emit(I_SPST);
      s->d = i.a;
      s->imm = spill_disp[i.d];
      continue;
    }
    if (i.op == I_MOV && i.a >= NPHYS && spill_disp[i.a] && !(i.d >= NPHYS && spill_disp[i.d])) {
      Ins *s = emit(I_SPLD);
      s->d = i.d;
      s->imm = spill_disp[i.a];
      continue;
    }
    int u[8], nu = ins_uses(&i, u), d[8], nd = ins_defs(&i, d);
    int tmp_of[8] = {0}, vreg_of_tmp[8] = {0}, nt = 0;
    // the operand fields that name a spilled register get a temporary (one per register)
    int *fields[7] = {&i.d, &i.a, &i.b};
    int nfields = 3;
    if (i.op == I_CALLSAVE)
      for (int q = 0; q < i.nargs; q++)
        if (i.args[q]) fields[nfields++] = &i.args[q];
    for (int f = 0; f < nfields; f++) {
      int v = *fields[f];
      if (v < NPHYS || !spill_disp[v]) continue;
      int t = -1;
      for (int j = 0; j < nt; j++)
        if (vreg_of_tmp[j] == v) t = tmp_of[j];
      if (t < 0) {
        t = newv();
        vreg_of_tmp[nt] = v;
        tmp_of[nt++] = t;
      }
      *fields[f] = t;
    }
    for (int j = 0; j < nt; j++) {
      int v = vreg_of_tmp[j];
      bool read = false;
      for (int q = 0; q < nu; q++) read |= u[q] == v;
      if (read) {
        Ins *s = emit(I_SPLD);
        s->d = tmp_of[j];
        s->imm = spill_disp[v];
      }
    }
    *emit(i.op) = i;
    for (int j = 0; j < nt; j++) {
      int v = vreg_of_tmp[j];
      bool written = false;
      for (int q = 0; q < nd; q++) written |= d[q] == v;
      if (written) {
        Ins *s = emit(I_SPST);
        s->d = tmp_of[j];
        s->imm = spill_disp[v];
      }
    }
  }
}

// ---------------------------------------------------------------- emission
static int R(int v) { return v < NPHYS ? v : iv[v].reg; }

typedef struct {
  int label, kind, line;
} RStub;
static RStub *rstubs;
static int nrstubs, caprstubs;

static int stub_label(int kind, int line) {
  for (int k = 0; k < nrstubs; k++)
    if (rstubs[k].kind == kind && rstubs[k].line == line) return rstubs[k].label;
  if (nrstubs == caprstubs) {
    int cap = caprstubs ? caprstubs * 2 : 64;
    RStub *n = xalloc(sizeof(RStub) * (u64)cap);
    memcpy(n, rstubs, sizeof(RStub) * (u64)nrstubs);
    rstubs = n;
    caprstubs = cap;
  }
  int l = new_label();
  rstubs[nrstubs++] = (RStub){l, kind, line};
  return l;
}

// movzx r32, r8 (a REX prefix makes sil and dil the low bytes, not dh and bh)
static void movzx8(int r) {
  b1(0x40 | (r >> 3) << 2 | (r >> 3));
  b1(0x0F), b1(0xB6), b1(0xC0 | (r & 7) << 3 | (r & 7));
}

// The code is emitted in two passes: first all but the paths seldom taken, then those (each ends in a jump back).
static int emit_pass;
static int next_emitted(int k) {
  int j = k + 1;
  while (emit_pass == 0 && j < nins && ins[j].op == I_COLDB) {
    while (j < nins && ins[j].op != I_COLDE) j++;
    j++;
  }
  return j;
}

// save_mask[k]: the registers a call may clobber that hold a value live across instruction k (an I_CALLSAVE)
static u32 *save_mask;

static void compute_save_masks(void) {
  save_mask = xalloc(sizeof(u32) * (u64)(nins + 1));
  int *calls = xalloc(sizeof(int) * (u64)(nins + 1)), nc = 0;
  for (int k = 0; k < nins; k++)
    if (ins[k].op == I_CALLSAVE) calls[nc++] = k;
  if (!nc) return;
  for (int x = NPHYS; x < nvregs; x++) {
    int r = iv[x].reg;
    if (iv[x].end < 0 || r < 0 || !(CALLER_SAVED >> r & 1)) continue;
    // (--regalloc-holes) each range where x is live, not the hull: in a hole the register may hold another value
    Range hull = {iv[x].start, iv[x].end};
    const Range *rs = opt_ra_holes ? vr[x] : &hull;
    int nrs = opt_ra_holes ? nvr[x] : 1;
    for (int g = 0; g < nrs; g++) {
      int lo = 0, hi = nc; // the first call after the range's start
      while (lo < hi) {
        int mid = (lo + hi) / 2;
        if (2 * calls[mid] > rs[g].s) hi = mid;
        else lo = mid + 1;
      }
      for (int c = lo; c < nc && 2 * calls[c] + 1 < rs[g].e; c++) save_mask[calls[c]] |= 1u << r;
    }
  }
}

static void emit_ins(int k, int nkept, const int *kept) {
  {
    Ins *i = &ins[k];
    int d = i->d ? R(i->d) : 0, a = i->a ? R(i->a) : 0, b = i->b ? R(i->b) : 0;
    switch (i->op) {
    case I_NOP: case I_COLDB: case I_COLDE: break;
    case I_LABEL: place(i->aux); break;
    case I_JMP: {
      int j = next_emitted(k); // a jump to the label that follows is no jump
      while (j < nins && ins[j].op == I_LABEL && ins[j].aux != i->aux) j = next_emitted(j);
      if (j < nins && ins[j].op == I_LABEL && ins[j].aux == i->aux) break;
      jmp(i->aux);
      break;
    }
    case I_JCC: jcc(i->cc, i->aux); break;
    case I_PANIC: {
      int l = stub_label((int)i->imm, i->aux);
      if (i->cc < 0) jmp(l);
      else jcc(i->cc, l);
      break;
    }
    case I_LI: mov_ri(d, (u64)i->imm); break;
    case I_MOV: mov_rr(d, a); break;
    case I_ALU: alu_rr(i->aux, d, a); break;
    case I_ALUI: alu_ri(i->aux, d, i->imm); break;
    case I_CMP: alu_rr(ALU_CMP, d, a); break;
    case I_CMPI: alu_ri(ALU_CMP, d, i->imm); break;
    case I_TEST: test_rr(d, d); break;
    case I_SETCC:
      b1(0x40 | (d >> 3)), b1(0x0F), b1(0x90 | i->cc), b1(0xC0 | (d & 7));
      movzx8(d);
      break;
    case I_CMOV: cmov(i->cc, d, a); break;
    case I_IMUL: ins_rr(1, 0x0F, 0xAF, d, a); break;
    case I_NOT: ins_rr(1, 0xF7, -1, 2, d); break;
    case I_SHI: shift_ri(i->w, i->aux, d, (int)i->imm); break;
    case I_SHCL: shift_cl(i->w, i->aux, d); break;
    case I_TRUNC:
      if (i->aux == 32) ins_rr(0, 0x89, -1, d, d);
      else if (i->aux == 16) ins_rr(0, 0x0F, 0xB7, d, d);
      else movzx8(d);
      break;
    case I_MULX: ins_rr(1, 0xF7, -1, 4, a); break;
    case I_DIVX: {
      int zero = 0;
      if (i->imm) {
        test_rr(a, a);
        zero = jcc8(CC_E);
      }
      ins_rr(1, 0xF7, -1, 6, a); // div
      if (i->aux) mov_rr(RAX, RDX);
      if (i->imm) {
        if (!i->aux) {
          int end = jmp8();
          patch8(zero);
          mov_ri(RAX, 0);
          patch8(end);
        } else {
          patch8(zero);
        }
      }
      break;
    }
    case I_LOAD:
      if (i->aux == 8) ins_mem(0, 0x0F, 0xB6, d, a, i->imm);
      else if (i->aux == 16) ins_mem(0, 0x0F, 0xB7, d, a, i->imm);
      else if (i->aux == 32) ins_mem(0, 0x8B, -1, d, a, i->imm);
      else mov_rm(d, a, i->imm);
      break;
    case I_STORE:
      if (i->aux == 8) {
        if (d >= 4 && d < 8 && a < 8) b1(0x40); // (with a REX prefix the low byte of rsi is sil, not dh)
        ins_mem(0, 0x88, -1, d, a, i->imm);
      } else if (i->aux == 16) {
        b1(0x66);
        ins_mem(0, 0x89, -1, d, a, i->imm);
      } else if (i->aux == 32) {
        ins_mem(0, 0x89, -1, d, a, i->imm);
      } else {
        mov_mr(a, i->imm, d);
      }
      break;
    case I_LDPARAM: mov_rm(d, RBP, 16 + 8 * i->imm); break;
    case I_SUBRSP: alu_ri(ALU_SUB, RSP, i->imm); break;
    case I_ADDRSP: alu_ri(ALU_ADD, RSP, i->imm); break;
    case I_STARG: mov_mr(RSP, i->imm, a); break;
    case I_STARGI: store_imm(RSP, i->imm, (u32)i->imm2); break;
    case I_CALL: call(i->aux); break;
    case I_GLOBAL: {
      mov_ri(RCX, (u64)i->imm);
      ins_mem(0, 0x80, -1, 7, RCX, 0); // cmp byte [rcx], 0
      b1(0);
      int ok = jcc8(CC_NE);
      call(global_labels[i->aux]);
      mov_ri(RCX, (u64)i->imm);
      patch8(ok);
      mov_rm(d, RCX, 8);
      break;
    }
    case I_SYSCALL: b1(0x0F), b1(0x05); break;
    case I_RDTSC:
      b1(0x0F), b1(0x31);
      shift_ri(1, 4, RDX, 32);
      alu_rr(ALU_OR, RAX, RDX);
      break;
    case I_PAUSE: b1(0xF3), b1(0x90); break;
    case I_RET:
      for (int j = 0; j < nkept; j++) mov_rm(kept[j], RBP, -8 * (i64)(j + 1));
      b1(0xC9), b1(0xC3); // leave; ret
      break;
    case I_SPLD: mov_rm(d, RBP, i->imm); break;
    case I_SPST: mov_mr(RBP, i->imm, d); break;
    case I_INCM: inc_mem(a); break;
    case I_DECM: dec_mem(a); break;
    case I_CMPM8: cmp_mem_imm8(a, i->imm, (int)i->imm2); break;
    case I_CMPRM: alu_rm(ALU_CMP, d, a, i->imm); break;
    case I_STI: store_imm(a, i->imm, (u32)i->imm2); break;
    case I_LOADX:
      if (i->aux == 8) ins_idx(0, 0x0F, 0xB6, d, a, b, i->w, (int)i->imm);
      else if (i->aux == 16) ins_idx(0, 0x0F, 0xB7, d, a, b, i->w, (int)i->imm);
      else if (i->aux == 32) ins_idx(0, 0x8B, -1, d, a, b, i->w, (int)i->imm);
      else ins_idx(1, 0x8B, -1, d, a, b, i->w, (int)i->imm);
      break;
    case I_STOREX:
      if (i->aux == 8) {
        if (d >= 4 && d < 8 && a < 8 && b < 8) b1(0x40); // (sil and dil need a REX prefix)
        ins_idx(0, 0x88, -1, d, a, b, i->w, (int)i->imm);
      } else if (i->aux == 16) {
        b1(0x66);
        ins_idx(0, 0x89, -1, d, a, b, i->w, (int)i->imm);
      } else {
        ins_idx(i->aux == 64, 0x89, -1, d, a, b, i->w, (int)i->imm);
      }
      break;
    case I_CALLSAVE: {
      u32 m = save_mask[k] & ~(i->w ? 1u << RAX : 0);
      for (int r = 0; r < NPHYS; r++)
        if (m >> r & 1) push_r(r);
      for (int q = i->nargs - 1; q >= 0; q--) {
        if (i->args[q]) push_r(R(i->args[q]));
        else push_imm((u32)i->iargs[q]);
      }
      call(i->aux);
      if (i->nargs) alu_ri(ALU_ADD, RSP, 8 * i->nargs);
      for (int r = NPHYS - 1; r >= 0; r--)
        if (m >> r & 1) pop_r(r);
      break;
    }
    case I_REP: b1(0xF3), b1(i->aux); break;
    case I_MEMEQ: {
      // eight bytes at a time while eight are left, then `repe cmpsb` for the rest (gen.c's sequence)
      int top = (int)code.len;
      alu_ri(ALU_CMP, RCX, 8);
      int tail = jcc8(CC_B);
      mov_rm(RAX, RSI, 0);
      ins_mem(1, 0x3B, -1, RAX, RDI, 0); // cmp rax, [rdi]
      int differ = jcc8(CC_NE);
      alu_ri(ALU_ADD, RSI, 8);
      alu_ri(ALU_ADD, RDI, 8);
      alu_ri(ALU_SUB, RCX, 8);
      b1(0xEB), b1((u8)(top - ((int)code.len + 1)));
      patch8(tail);
      alu_rr(ALU_CMP, RAX, RAX); // ZF = 1 so that nothing left compares equal
      b1(0xF3), b1(0xA6);
      patch8(differ);
      setcc_movzx(CC_E);
      break;
    }
    case I_ATOM:
      if (i->aux == IN_CAS32 || i->aux == IN_CAS64) {
        b1(0xF0);
        ins_mem(i->aux == IN_CAS64, 0x0F, 0xB1, RSI, RDI, 0);
        if (i->aux == IN_CAS32) ins_rr(0, 0x89, -1, RAX, RAX);
      } else if (i->aux == IN_XADD64) {
        b1(0xF0);
        ins_mem(1, 0x0F, 0xC1, RAX, RDI, 0);
      } else {
        ins_mem(0, 0x87, -1, RAX, RDI, 0);
        ins_rr(0, 0x89, -1, RAX, RAX);
      }
      break;
    case I_MCALL: b1(0xFF), b1(0xD0); break;
    case I_BLOB: emit_blob(i->aux); break;
    default: fatal("internal: ra: cannot emit %d", i->op);
    }
  }
}

static void emit_code(int nkept, const int *kept) {
  compute_save_masks();
  for (emit_pass = 0; emit_pass < 2; emit_pass++) {
    bool cold = false;
    for (int k = 0; k < nins; k++) {
      if (ins[k].op == I_COLDB) cold = true;
      if (cold == (emit_pass == 1)) emit_ins(k, nkept, kept);
      if (ins[k].op == I_COLDE) cold = false;
    }
  }
}

// --regalloc-dump: the IR of every function this backend compiles, with the registers given, on stderr.
static void dump(Func *f) {
  static const char *names[] = {"rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11",
                                "r12", "r13", "r14", "r15"};
  Buf b = {0};
  buf_fmt(&b, "== %s\n", f->name);
  for (int k = 0; k < nins; k++) {
    Ins *i = &ins[k];
    buf_fmt(&b, "%d op%d", k, i->op);
    int *fs[3] = {&i->d, &i->a, &i->b};
    for (int q = 0; q < 3; q++) {
      int v = *fs[q];
      if (v >= NPHYS) buf_fmt(&b, " v%d=%s[%d,%d]%s", v, iv[v].reg >= 0 ? names[iv[v].reg] : iv[v].reg == -1 ? "spilled" : "none", iv[v].start, iv[v].end, spill_disp[v] ? "(slot)" : "");
      else if (v) buf_fmt(&b, " %s", names[v]);
      else buf_fmt(&b, " -");
    }
    for (int q = 0; q < i->nargs; q++)
      if (i->args[q]) buf_fmt(&b, " arg v%d=%s", i->args[q], names[iv[i->args[q]].reg]);
      else buf_fmt(&b, " arg #%ld", (long)i->iargs[q]);
    buf_fmt(&b, " imm=%ld aux=%d cc=%d w=%d\n", (long)i->imm, i->aux, i->cc, i->w);
  }
  plat_write(2, b.p, b.len);
}

void ra_gen_func(Func *f) {
  cur_fn = f;
  nins = 0;
  nvregs = NPHYS;
  nrstubs = 0;
  rloop = NULL;
  nrscope = 0;
  nrblocks = 0;
  var_reg = xalloc(sizeof(int) * (u64)(f->nvars + 1));
  var_mut = xalloc(sizeof(bool) * (u64)(f->nvars + 1));
  is_var_reg = NULL;
  cap_isvar = 0;
  mark_assigned(f->body);
  exit_label = new_label();
  ret_reg = has_value(f->ret) ? newv() : 0;
  // the parameters, from their slots
  int nparams = f->nparams;
  int *pregs = xalloc(sizeof(int) * (u64)(nparams + 1));
  for (int k = 0; k < nparams; k++) {
    int v = vreg_of(f->vars[k]);
    pregs[k] = v;
    if (!v) continue;
    Ins *i = emit(I_LDPARAM);
    i->d = v;
    i->imm = k;
  }
  for (int k = 0; k < nparams; k++) scope_push(f->vars[k]);
  int v = lower(f->body);
  if (ret_reg && v) e_mov(ret_reg, v);
  scope_pop_to(0);
  e_label(exit_label);
  if (ret_reg) e_mov(RAX, ret_reg);
  emit(I_RET)->aux = ret_reg != 0;

  // allocate: spill and rewrite until every register has a machine register
  nslots_ra = 0;
  int cap = 0;
  first_tmp = 1 << 30;
  spill_disp = NULL;
  param_of = NULL;
  for (int round = 0;; round++) {
    if (round > 20) fatal("internal: ra: allocation does not settle in %s", f->name);
    if (nvregs + 1 > cap) {
      int ncap = nvregs * 2 + 64;
      i64 *sd = xalloc(sizeof(i64) * (u64)ncap);
      int *po = xalloc(sizeof(int) * (u64)ncap);
      if (spill_disp) memcpy(sd, spill_disp, sizeof(i64) * (u64)cap), memcpy(po, param_of, sizeof(int) * (u64)cap);
      else for (int k = 0; k < nparams; k++) if (pregs[k]) po[pregs[k]] = k + 1;
      spill_disp = sd;
      param_of = po;
      cap = ncap;
    }
    iv = xalloc(sizeof(Interval) * (u64)(nvregs + 1));
    for (int k = 0; k < nvregs; k++) iv[k].hint = -1, iv[k].nospill = k >= first_tmp;
    liveness();
    bool done = scan();
    if (opt_ra_dump) {
      Buf b = {0};
      buf_fmt(&b, "round %d: %d instructions, %d registers, done %d; spilled:", round, nins, nvregs, done);
      for (int v = NPHYS; v < nvregs; v++)
        if (iv[v].reg == -1) buf_fmt(&b, " v%d", v);
      buf_fmt(&b, "\n");
      plat_write(2, b.p, b.len);
    }
    if (done) break;
    if (first_tmp > nvregs) first_tmp = nvregs; // the temporaries a rewrite makes, from here on, must not spill
    rewrite_spills();
  }

  if (opt_ra_dump) dump(f);
  // callee-saved registers in use
  static const int keep[] = {RBX, R12, R13, R14, R15};
  int kept[5], nkept = 0;
  for (int k = 0; k < 5; k++) {
    bool used = false;
    for (int x = NPHYS; x < nvregs && !used; x++) used = iv[x].end >= 0 && iv[x].reg == keep[k];
    if (used) kept[nkept++] = keep[k];
  }
  // the kept registers take the first slots: shift the spill slots below them
  for (int k = 0; k < nins; k++)
    if ((ins[k].op == I_SPLD || ins[k].op == I_SPST) && ins[k].imm < 0) ins[k].imm -= 8 * nkept;
  u32 frame = (u32)(8 * (nslots_ra + nkept) + 15) & ~15u;

  b1(0x55); // push rbp
  mov_rr(RBP, RSP);
  if (frame) alu_ri(ALU_SUB, RSP, frame);
  for (int k = 0; k < nkept; k++) mov_mr(RBP, -8 * (i64)(k + 1), kept[k]);
  emit_code(nkept, kept);
  for (int k = 0; k < nrstubs; k++) {
    place(rstubs[k].label);
    push_imm((u32)rstubs[k].line);
    push_imm((u32)rstubs[k].kind);
    call(rt_label("Rt.panic"));
  }
}
