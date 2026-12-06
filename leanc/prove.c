// Prover: which of a function's runtime checks can never fire.
//
// The code generator guards every array access, every operation on Nat that
// could leave 64 bits, every Option.get!, panic! and the end of every match.
// This pass walks a function the way it runs and keeps, for the path it is
// on, what is known as linear inequalities between values: an index is below
// a bound it was compared with, a loop counter is below its limit, an array
// that was only written to has kept its size. Where those facts rule out a
// check's failure the check is marked and no code is emitted for it.
//
//  - A value is `c + k1*x1 + ...` over atoms. An atom is the result of
//    something that is not linear (a size, a field, a quotient, a call), and
//    the same pure expression of the same atoms is the same atom.
//  - A loop is entered knowing nothing of the variables it assigns except a
//    few guessed invariants (a counter only grows, an array does not shrink,
//    two counters keep their distance). Guesses that the loop's body does not
//    preserve are dropped and the body is walked again until none is.
//  - A check holds if the facts and its negation have no solution over the
//    rationals (Fourier-Motzkin elimination, cut off when it grows).
//
// Everything here errs to one side: a fact is recorded only when it is
// certain, and a check that cannot be shown safe stays in the program.
#include "leanc.h"

#define LMAX 8
#define INF 0x7fffffffffffffffll
#define BIG (1ll << 62) // a Nat shown to stay below this is not checked for leaving 64 bits
#define mulov __builtin_mul_overflow
#define addov __builtin_add_overflow

typedef struct {
  i64 c;
  int n;
  int at[LMAX];
  i64 k[LMAX];
} Lin; // c + sum of k[i] * atom at[i], the atoms in rising order; as a fact: this is >= 0

enum { A_FRESH = 1, A_LIN, A_GLOBAL, A_STR, A_SIZE, A_PROJ, A_UPD, A_CTOR, A_ARRLIT, A_OP, A_ITE };
typedef struct {
  int kind;
  u64 num;
  void *ptr;
  int nargs, args; // args: offset in pool
  int lin;         // A_LIN: index in lins
  i64 ub, lb;      // no value of this atom is above ub (INF: not known) or below lb
  int def, ndef;   // rows of defs that hold of this atom wherever it is met
  int head;        // the newest fact that mentions it (index + 1 into links)
  int next;
} Term;

#define GROW(p, n, cap)                                                        \
  if ((n) >= (cap)) {                                                          \
    int c2_ = (cap) ? 2 * (cap) : 1024;                                        \
    void *q_ = xalloc((u64)c2_ * sizeof *(p));                                 \
    if (p) memcpy(q_, (p), (u64)(cap) * sizeof *(p));                            \
    (p) = q_;                                                                  \
    (cap) = c2_;                                                               \
  }

static Term *terms;
static int nterms, capterms, buckets[4096];
static int *pool, npool, cappool;
static Lin *lins, *defs, *facts;
static int nlins, caplins, ndefs, capdefs, nfacts, capfacts;
static int *links, caplinks; // links[fact * LMAX + j]: the next older fact with that atom
static int dead;             // index + 1 of a fact that cannot hold: the path is never taken
static Lin *arena;
static int asp;
static Lin *cur; // the value of every variable of the function
static Var **fvars;
static int nfv;
static bool recording, created;

bool opt_keep_checks, opt_whole;
const char *opt_unproven, *opt_proven[16];
int nopt_proven, prove_total[5], prove_done[5], prove_kernel[5], prove_missed;
const char *opt_kernel[16];
int nopt_kernel;

// ------------------------------------------------------------ linear forms
static Lin lconst(i64 c) {
  Lin l;
  memset(&l, 0, sizeof l);
  l.c = c;
  return l;
}
static Lin latom(int a) {
  Lin l = lconst(0);
  l.n = 1, l.at[0] = a, l.k[0] = 1;
  return l;
}
static bool leq(const Lin *a, const Lin *b) {
  if (a->c != b->c || a->n != b->n) return false;
  for (int i = 0; i < a->n; i++)
    if (a->at[i] != b->at[i] || a->k[i] != b->k[i]) return false;
  return true;
}

// r = ka*a + kb*b; false if a number leaves 64 bits or there are too many atoms
static bool ladd(Lin *r, const Lin *a, i64 ka, const Lin *b, i64 kb) {
  Lin o = lconst(0);
  i64 t, u, k;
  if (mulov(a->c, ka, &t) || mulov(b->c, kb, &u) || addov(t, u, &o.c)) return false;
  int i = 0, j = 0;
  while (i < a->n || j < b->n) {
    int x;
    if (j >= b->n || (i < a->n && a->at[i] < b->at[j])) {
      x = a->at[i];
      if (mulov(a->k[i++], ka, &k)) return false;
    } else if (i >= a->n || b->at[j] < a->at[i]) {
      x = b->at[j];
      if (mulov(b->k[j++], kb, &k)) return false;
    } else {
      x = a->at[i];
      if (mulov(a->k[i++], ka, &t) || mulov(b->k[j++], kb, &u) || addov(t, u, &k)) return false;
    }
    if (!k) continue;
    if (o.n == LMAX) return false;
    o.at[o.n] = x, o.k[o.n++] = k;
  }
  *r = o;
  return true;
}
static bool lsub(Lin *r, Lin a, Lin b, i64 c) { // r = a - b + c
  Lin one = lconst(c);
  return ladd(r, &a, 1, &b, -1) && ladd(r, r, 1, &one, 1);
}

// The least value a linear form can take, from the bounds of its atoms (-INF: not known).
static i64 llb(const Lin *l) {
  i64 s = l->c, t;
  for (int i = 0; i < l->n; i++) {
    i64 b = l->k[i] > 0 ? terms[l->at[i]].lb : terms[l->at[i]].ub;
    if (b == INF || mulov(b, l->k[i], &t) || addov(s, t, &s)) return -INF;
  }
  return s;
}

static i64 lub(const Lin *l) {
  i64 s = l->c, t;
  for (int i = 0; i < l->n; i++)
    if (l->k[i] > 0) {
      i64 u = terms[l->at[i]].ub;
      if (u == INF || mulov(u, l->k[i], &t) || addov(s, t, &s)) return INF;
    }
  return s < 0 ? 0 : s;
}

// ------------------------------------------------------------------- atoms
static int term(int kind, u64 num, void *ptr, int nargs, const int *args, const Lin *lin, i64 ub) {
  u64 h = (u64)kind * 0x9E3779B97F4A7C15ull ^ num * 0xC2B2AE3D27D4EB4Full ^ (u64)ptr;
  for (int i = 0; i < nargs; i++) h = h * 1000003 + (u64)args[i];
  if (lin) {
    h ^= (u64)lin->c;
    for (int i = 0; i < lin->n; i++) h = h * 31 + (u64)lin->at[i] * 7 + (u64)lin->k[i];
  }
  int b = (int)((h ^ h >> 31) & 4095);
  created = false;
  if (kind != A_FRESH)
    for (int t = buckets[b]; t; t = terms[t].next) {
      Term *x = &terms[t];
      if (x->kind == kind && x->num == num && x->ptr == ptr && x->nargs == nargs &&
          (!nargs || !memcmp(pool + x->args, args, 4 * (unsigned long)nargs)) && (!lin || leq(&lins[x->lin], lin)))
        return t;
    }
  GROW(terms, nterms, capterms);
  while (npool + nargs >= cappool) GROW(pool, cappool, cappool);
  Term *x = &terms[nterms];
  memset(x, 0, sizeof *x);
  x->kind = kind, x->num = num, x->ptr = ptr, x->nargs = nargs, x->args = npool, x->ub = ub, x->def = ndefs;
  if (nargs) memcpy(pool + npool, args, 4 * (unsigned long)nargs);
  npool += nargs;
  if (lin) {
    GROW(lins, nlins, caplins);
    x->lin = nlins;
    lins[nlins++] = *lin;
  }
  x->next = buckets[b], buckets[b] = nterms;
  created = true;
  return nterms++;
}
// A row that holds of the atom just made, wherever it is met.
static void def(int t, Lin row) {
  GROW(defs, ndefs, capdefs);
  defs[ndefs++] = row;
  terms[t].ndef++;
}
static void def_le(int t, Lin a, Lin b, i64 c) { // a <= b + c
  Lin r;
  if (lsub(&r, b, a, c)) def(t, r);
}

static i64 type_ub(Type *t) {
  t = ty_strip(t);
  if (ty_is_ptr(t) || t->kind == K_NAT || t->kind == K_ENUM) return INF;
  int b = ty_bits(t);
  return b >= 63 ? INF : (1ll << b) - 1;
}
static int fresh(Type *t) { return term(A_FRESH, 0, NULL, 0, NULL, NULL, type_ub(t)); }
static Lin lin_of(int a) { return terms[a].kind == A_LIN ? lins[terms[a].lin] : latom(a); }
static int atom_of(Lin l) {
  if (l.n == 1 && l.k[0] == 1 && !l.c) return l.at[0];
  int t = term(A_LIN, 0, NULL, 0, NULL, &l, lub(&l));
  if (created) def_le(t, latom(t), l, 0), def_le(t, l, latom(t), 0);
  return t;
}
static int op_term(int op, Type *t, int a, int b, int c, int n) {
  int args[3] = {a, b, c};
  return term(A_OP, (u64)op, ty_strip(t), n, args, NULL, type_ub(t));
}

static Lin size_of(int a) {
  Term *t = &terms[a];
  int *args = pool + t->args;
  if (t->kind == A_OP) switch (t->num) {
    case OP_ARR_SET: case OP_BA_SET: case OP_BA_PUTLE: case OP_VEC: return size_of(args[0]);
    case OP_ARR_PUSH: case OP_BA_PUSH: {
      Lin s = size_of(args[0]);
      s.c++;
      return s;
    }
    case OP_ARR_EMPTY: return lconst(0);
    case OP_ARR_REPLICATE: return lin_of(args[0]);
    case OP_CAST: // the bytes of a string written out in the program
      if (terms[args[0]].kind == A_STR && !terms[args[0]].ptr) return lconst(strlits[terms[args[0]].num].len);
    }
  if (t->kind == A_ARRLIT) return lconst(t->nargs);
  if (t->kind == A_GLOBAL && ((Global *)t->ptr)->init && ((Global *)t->ptr)->init->kind == E_ARRLIT)
    return lconst(((Global *)t->ptr)->init->nargs);
  return latom(term(A_SIZE, 0, NULL, 1, &a, NULL, 1ll << 47)); // nothing larger fits in memory
}

// ------------------------------------------------------------------- facts
static void fact(Lin l) {
  if (!l.n) {
    if (l.c >= 0) return;
    if (!dead) dead = nfacts + 1;
  }
  GROW(facts, nfacts, capfacts);
  while (LMAX * (nfacts + 1) >= caplinks) GROW(links, caplinks, caplinks);
  facts[nfacts] = l;
  for (int j = 0; j < l.n; j++) links[nfacts * LMAX + j] = terms[l.at[j]].head, terms[l.at[j]].head = nfacts * LMAX + j + 1;
  nfacts++;
}
static void fact_le(Lin a, Lin b, i64 c) { // a <= b + c
  Lin r;
  if (lsub(&r, b, a, c)) fact(r);
}
static void pop(int to) {
  while (nfacts > to) {
    Lin *l = &facts[--nfacts];
    for (int j = l->n - 1; j >= 0; j--) terms[l->at[j]].head = links[nfacts * LMAX + j];
  }
  if (dead > nfacts) dead = 0;
}

#define RMAX 160
static Lin rows[2][RMAX + 8];

static i64 gcd(i64 a, i64 b) {
  if (a < 0) a = -a;
  if (b < 0) b = -b;
  while (b) {
    i64 t = a % b;
    a = b, b = t;
  }
  return a;
}

// Whether the rows (each >= 0) have no solution: one atom after another is eliminated by adding,
// for each pair of rows that bound it from the two sides, the row that follows from both.
static bool refute(int n) {
  int w = 0;
  for (int round = 0; round < 48; round++) {
    Lin *r = rows[w], *o = rows[w ^ 1];
    int ids[96], pos[96], neg[96], na = 0;
    for (int i = 0; i < n; i++) {
      if (!r[i].n && r[i].c < 0) return true;
      for (int j = 0; j < r[i].n; j++) {
        int a = 0;
        while (a < na && ids[a] != r[i].at[j]) a++;
        if (a == 96) continue;
        if (a == na) ids[na] = r[i].at[j], pos[na] = neg[na] = 0, na++;
        if (r[i].k[j] > 0) pos[a]++;
        else neg[a]++;
      }
    }
    if (!na) return false;
    int best = 0;
    for (int a = 1; a < na; a++)
      if (pos[a] * neg[a] - pos[a] - neg[a] < pos[best] * neg[best] - pos[best] - neg[best]) best = a;
    int x = ids[best], m = 0, np = 0, nn = 0, ip[RMAX], in[RMAX];
    i64 kp[RMAX], kn[RMAX];
    for (int i = 0; i < n; i++) {
      i64 k = 0;
      for (int j = 0; j < r[i].n; j++)
        if (r[i].at[j] == x) k = r[i].k[j];
      if (!k) o[m++] = r[i];
      else if (k > 0) ip[np] = i, kp[np++] = k;
      else in[nn] = i, kn[nn++] = -k;
    }
    for (int p = 0; p < np; p++)
      for (int q = 0; q < nn; q++) {
        Lin t;
        i64 g0 = gcd(kn[q], kp[p]);
        if (!ladd(&t, &r[ip[p]], kn[q] / g0, &r[in[q]], kp[p] / g0)) continue;
        i64 g = 0;
        for (int j = 0; j < t.n; j++) g = gcd(g, t.k[j]);
        if (g > 1) { // whole numbers: the constant can be rounded down
          for (int j = 0; j < t.n; j++) t.k[j] /= g;
          t.c = t.c >= 0 ? t.c / g : t.c < -BIG ? t.c / g : -((-t.c + g - 1) / g);
        }
        if (!t.n) {
          if (t.c < 0) return true;
          continue;
        }
        bool dup = false;
        for (int i = 0; i < m && !dup; i++) dup = leq(&o[i], &t);
        if (dup) continue;
        if (m >= RMAX) return false;
        o[m++] = t;
      }
    n = m, w ^= 1;
  }
  return false;
}

// Gathers into rows[0] what is known of the atoms of `seed` and of the atoms those are related to.
static int gather(const Lin *seed, int n) {
  static int *stamp, capstamp, now;
  while (nfacts >= capstamp) GROW(stamp, capstamp, capstamp);
  now++;
  int atoms[64], na = 0, done = 0;
  for (int j = 0; j < seed->n; j++) atoms[na++] = seed->at[j];
  for (int round = 0; round < 6; round++)
    for (int stop = na; done < stop && n < 100; done++) {
      int a = atoms[done];
      Term *t = &terms[a];
      Lin x = latom(a), top = lconst(t->ub);
      rows[0][n] = x, rows[0][n++].c = -t->lb;
      if (t->ub != INF && ladd(&rows[0][n], &top, 1, &x, -1)) n++;
      for (int d = 0, h = t->head; (d < t->ndef || h) && n < 100;) {
        Lin *l;
        if (d < t->ndef) l = &defs[t->def + d++];
        else {
          int f = (h - 1) / LMAX;
          h = links[h - 1];
          if (stamp[f] == now) continue;
          stamp[f] = now;
          l = &facts[f];
        }
        rows[0][n++] = *l;
        for (int j = 0; j < l->n; j++) {
          int b = 0;
          while (b < na && atoms[b] != l->at[j]) b++;
          if (b == na && na < 64) atoms[na++] = l->at[j];
        }
      }
    }
  for (; done < na && n < 100; done++) rows[0][n++] = latom(atoms[done]);
  return n;
}

// Whether `goal >= 0` on every path that reaches here.
static bool prove(Lin goal) {
  if (dead) return true;
  if (!goal.n) return goal.c >= 0;
  Lin one = lconst(-1);
  if (!ladd(&rows[0][0], &goal, -1, &one, 1)) return false;
  return refute(gather(&goal, 1));
}
static bool prove_le(Lin a, Lin b, i64 c) { // a <= b + c
  Lin r;
  return lsub(&r, b, a, c) && prove(r);
}
// Whether no path reaches here: the newest facts contradict what else is known.
static bool unreachable(void) {
  if (dead) return true;
  for (int f = nfacts - 1; f >= 0 && f >= nfacts - 3; f--)
    if (refute(gather(&facts[f], 0))) return true;
  return false;
}

// x is a - b cut off at zero (Nat subtraction): once it is known to be at least 1, it is a - b.
static void exact_sub(Lin x) {
  if (x.n != 1 || x.k[0] != 1 || x.c) return;
  Term *t = &terms[x.at[0]];
  Lin r;
  if (t->kind == A_OP && t->num == OP_SUB && t->ptr == ty_nat && t->nargs == 2 && prove_le(lconst(1), x, 0) &&
      lsub(&r, lin_of(pool[t->args]), lin_of(pool[t->args + 1]), 0))
    fact_le(x, r, 0);
}

// What a condition's being true (or false) says.
static void assume(Lin v, bool truth) {
  if (!v.n) {
    if ((v.c != 0) != truth) fact(lconst(-1));
    return;
  }
  if (v.n != 1 || v.k[0] != 1 || v.c) return;
  Term *t = &terms[v.at[0]];
  int *args = pool + t->args, op = (int)t->num;
  if (t->kind == A_ITE) {
    Lin c = lin_of(args[0]), x = lin_of(args[1]), y = lin_of(args[2]);
    if (!x.n && (x.c != 0) != truth) assume(c, false), assume(y, truth);
    else if (!y.n && (y.c != 0) != truth) assume(c, true), assume(x, truth);
    return;
  }
  if (t->kind != A_OP) return;
  Lin a = lin_of(args[0]), b = t->nargs > 1 ? lin_of(args[1]) : lconst(0);
  if (op == OP_LNOT) {
    assume(a, !truth);
    return;
  }
  if (!truth) op = op == OP_LT ? OP_GE : op == OP_GE ? OP_LT : op == OP_LE ? OP_GT : op == OP_GT ? OP_LE : op == OP_EQ ? OP_NE : op == OP_NE ? OP_EQ : 0;
  if (op == OP_LT) fact_le(a, b, -1);
  else if (op == OP_LE) fact_le(a, b, 0);
  else if (op == OP_GT) fact_le(b, a, -1);
  else if (op == OP_GE) fact_le(b, a, 0);
  else if (op == OP_EQ) fact_le(a, b, 0), fact_le(b, a, 0);
  else if (op == OP_NE && !b.n && !b.c) fact_le(lconst(1), a, 0); // nothing here is below zero
  else if (op == OP_NE && !a.n && !a.c) fact_le(lconst(1), b, 0);
  if (op) exact_sub(a), exact_sub(b);
}

// --------------------------------------------------------------- contracts
// What holds between a function and its callers, found by trial over the whole program: every
// caller is assumed to keep a function's claims about its arguments, and the function its claims
// about its result. A claim that some caller, or some return, cannot be shown to keep is weakened
// or dropped, and whoever relied on it is walked again, until nothing changes. What is left holds
// by induction over the program's run: a claim is only ever relied on after it was established.
enum { K_REL = 1, K_LADDER, K_LO, K_HI };
typedef struct {
  int kind;      // REL: c + sum of k * measure(slot) >= 0; LADDER: measure <= c, c rising along `ladder`;
  int n, slot[3]; // LO, HI: an array's size is at least (at most) c, c set by the sizes met
  i64 k[3], c;
  bool live, set;
  int level, tries;
} Claim;
struct Contract {
  Claim *pre, *post; // slots: the parameters in order, then the result
  int npre, npost;
  int pre_ver, post_ver, seen_pre;
  long seen_sum;
  Func **callees;
  int ncallees;
  struct Kept **kept; // the fields and constants its last walk looked at, and their versions added up as it saw them
  int nkept, capkept;
  long seen_kept;
  bool walked;
};
static const i64 ladder[] = {15, 255, 65535, 0xffffffffll, 1ll << 48};
static Func *curf;
static Global *curg;
static Expr *top;  // the function's own block: a return to it is a return from the function
static Lin *pm;    // the measures of the parameters, and room for the result's
static int bumps, nwalks, nrounds;
static bool strict; // false at first: sizes are gathered and no claim is yet held to anything

static bool is_arr(Type *t);
static void field_check(Type *t, int tag, int field, Type *ft, Lin v);
static bool measure(Type *t, Lin v, Lin *m);
static bool prove(Lin goal);
static void fact(Lin l);

static bool claim_row(Claim *c, Lin *m, Lin *row) {
  if (!c->live || ((c->kind == K_LO || c->kind == K_HI) && !c->set)) return false;
  *row = lconst(c->kind == K_LO ? -c->c : c->c);
  for (int j = 0; j < c->n; j++)
    if (!ladd(row, row, 1, &m[c->slot[j]], c->k[j])) return false;
  return true;
}
// Holds the claims to these measures: one that cannot be shown is weakened or dropped.
static void claims_check(Claim *cs, int n, Lin *m, int *ver) {
  for (int i = 0; i < n; i++) {
    Claim *c = &cs[i];
    Lin row, v = m[c->slot[0]];
    while (c->live) {
      if ((c->kind == K_LO || c->kind == K_HI) && !v.n) { // a size that is known: the bound is moved to take it in
        if (!c->set || (c->kind == K_LO ? v.c < c->c : v.c > c->c)) c->c = v.c, c->set = true, (*ver)++, bumps++;
        break;
      }
      if (claim_row(c, m, &row) && prove(row)) break;
      bool sized = c->kind == K_LO || c->kind == K_HI;
      if (strict && sized && c->set && !c->tries++) c->set = false; // found while less was known: once more
      bool unset = sized && !c->set;
      if (!strict && !unset) break; // while bounds are still being found, nothing is given up
      if (c->kind == K_LADDER && c->level < 4) c->c = ladder[++c->level];
      else if (unset) { // the best bound that can be shown of this size, by halving
        bool lo = c->kind == K_LO;
        i64 yes = lo ? 1 : 1 << 24, no = lo ? 1 << 24 : -1;
        Lin b = lconst(yes);
        if (lo ? !(lsub(&row, v, b, 0) && prove(row)) : !(lsub(&row, b, v, 0) && prove(row))) {
          if (!strict) break;
          c->live = false;
        }
        while (c->live && (lo ? no - yes : yes - no) > 1) {
          i64 mid = yes + (no - yes) / 2;
          b = lconst(mid);
          if (lo ? lsub(&row, v, b, 0) && prove(row) : lsub(&row, b, v, 0) && prove(row)) yes = mid;
          else no = mid;
        }
        c->c = yes, c->set = true;
      } else c->live = false;
      (*ver)++, bumps++;
    }
  }
}
// While sizes are being found only the size bounds are assumed: the relations, all guessed at once,
// contradict each other, and from a contradiction anything follows.
static void claims_assume(Claim *cs, int n, Lin *m) {
  Lin row;
  for (int i = 0; i < n; i++) {
    Claim *c = &cs[i];
    bool sized = c->kind == K_LO || c->kind == K_HI;
    if (!(strict || sized) || !claim_row(c, m, &row)) continue;
    Lin v = m[c->slot[0]];
    if (c->n != 1 || v.n != 1 || v.k[0] != 1 || v.c) {
      fact(row);
      continue;
    }
    Term *t = &terms[v.at[0]]; // a bound of the value itself, which then holds wherever the value goes
    if (c->kind == K_LO && c->c > t->lb) t->lb = c->c;
    if (c->kind != K_LO && c->c < t->ub) t->ub = c->c;
  }
}
// What every value of a structure keeps true of one of its fields: an array's size between two
// bounds, a number below one. Held to wherever such a value is made; relied on wherever a field is read.
typedef struct Kept {
  Type *t;
  int tag, field, n;
  Claim c[2];
  int ver, stamp;
  struct Kept *next;
} Kept;
static Kept *fieldtab[1024];
static Type *opened[512]; // types whose values also come from outside the program: nothing is claimed
static int nopened, walk_id;

static Kept *field_claims(Type *t, int tag, int field, Type *ft) { // (tag -1: `t` is a constant, not a type)
  if (tag >= 0) t = ty_strip(t);
  Kept **slot = &fieldtab[(((u64)t >> 4) * 31 + (u64)tag * 7 + (u64)field) & 1023], *f;
  for (f = *slot; f; f = f->next)
    if (f->t == t && f->tag == tag && f->field == field) break;
  bool made = !f;
  if (made) {
    f = xalloc(sizeof *f);
    f->t = t, f->tag = tag, f->field = field, f->next = *slot, *slot = f;
  }
  if (curf && curf->contract && f->stamp != walk_id) { // the function now depends on what is kept of this
    struct Contract *c = curf->contract;
    f->stamp = walk_id;
    GROW(c->kept, c->nkept, c->capkept);
    c->kept[c->nkept++] = f, c->seen_kept += f->ver;
  }
  if (!made || !opt_whole) return f;
  for (int i = 0; i < nopened; i++)
    if (opened[i] == t) return f;
  if (is_arr(ft)) f->c[0] = (Claim){K_LO, 1, {0}, {1}, .live = true}, f->c[1] = (Claim){K_HI, 1, {0}, {-1}, .live = true}, f->n = 2;
  else if (ty_is_int(ft) && type_ub(ft) == INF) f->c[0] = (Claim){K_LADDER, 1, {0}, {-1}, ladder[0], .live = true}, f->n = 1;
  return f;
}
static void open_type(Type *t) {
  t = ty_strip(t);
  if (!ty_is_ptr(t) || t->kind == K_STRING || t->kind == K_BYTES || nopened == 512) return;
  for (int i = 0; i < nopened; i++)
    if (opened[i] == t) return;
  opened[nopened++] = t;
  for (int h = 0; h < 1024; h++)
    for (Kept *f = fieldtab[h]; f; f = f->next)
      if (f->t == t && f->n) f->n = 0, f->ver++, bumps++;
  if (t->kind == K_ARRAY || t->kind == K_OPTION) open_type(t->elem);
  else if (t->kind == K_PROD) open_type(t->a), open_type(t->b);
  else
    for (int c = 0; c < ty_nctors(t); c++)
      for (int k = 0; k < ty_ctor_nfields(t, c); k++) open_type(ty_ctor_field(t, c, k));
}
// A value of the structure is made with this in the field.
static void field_check(Type *t, int tag, int field, Type *ft, Lin v) {
  Kept *f = field_claims(t, tag, field, ft);
  Lin m;
  if (f->n && measure(ft, v, &m)) claims_check(f->c, f->n, &m, &f->ver);
}

// The function returns `v`.
static void leave(Lin v) {
  if (curg) field_check((Type *)curg, -1, 0, curg->type, v); // a constant: what its value is kept to wherever it is read
  if (!curf || !curf->contract) return;
  struct Contract *c = curf->contract;
  if (c->npost && measure(curf->ret, v, &pm[curf->nparams])) claims_check(c->post, c->npost, pm, &c->post_ver);
}

// --------------------------------------------------------------- the walk
static Lin *alloc(int n) {
  if (asp + n > (1 << 21)) fatal("leanc: a function too deeply nested to prove its checks");
  asp += n;
  return arena + asp - n;
}
static Lin *save(void) {
  Lin *m = alloc(nfv);
  memcpy(m, cur, (unsigned long)nfv * sizeof(Lin));
  return m;
}
static void restore(Lin *m) { memcpy(cur, m, (unsigned long)nfv * sizeof(Lin)); }
static Lin *segment(int from, int *n) { // the facts from `from` on, set aside
  *n = nfacts - from;
  Lin *s = alloc(*n);
  memcpy(s, facts + from, (unsigned long)*n * sizeof(Lin));
  return s;
}
static void again(Lin *s, int n) {
  for (int i = 0; i < n; i++) fact(s[i]);
}

static bool is_num(Type *t) { return !ty_is_ptr(ty_strip(t)); }
static bool is_arr(Type *t) { return ty_strip(t)->kind == K_ARRAY || ty_strip(t)->kind == K_BYTES; }
// What is compared of a value where two paths meet: the number, or an array's size.
static bool measure(Type *t, Lin v, Lin *m) {
  if (is_arr(t)) *m = size_of(atom_of(v));
  else if (is_num(t)) *m = v;
  else return false;
  return true;
}

static void mark(Expr *e, bool ok) {
  if (recording) e->safe = !ok ? 2 : e->safe == 2 ? 2 : 1;
}

typedef struct {
  int kind; // 0: a number, or an array's size, does not fall; 1: does not rise; with `u`, their distance from another's
  Var *v, *u;
  Lin base;
  bool live, exits;
  bool konst; // v <= base.c, a constant; raised once to what the body leaves, then given up
  int raised;
} Cand;
typedef struct Loop {
  Expr *e;
  Cand *cands;
  int ncands;
  bool last, broke, dropped;
  struct Loop *up;
} Loop;
static Loop *loop;

static bool cand_row(Cand *c, Lin *row) {
  Lin v, u;
  if (!measure(c->v->type, cur[c->v->id], &v)) return false;
  if (c->u && !(measure(c->u->type, cur[c->u->id], &u) && ladd(&v, &v, 1, &u, -1))) return false;
  return ladd(row, &v, c->kind ? -1 : 1, &c->base, c->kind ? 1 : -1);
}
// At the end of a turn of the loop: the guesses that do not hold here are dropped.
static void turn_end(Loop *l) {
  for (int i = 0; i < l->ncands; i++) {
    Cand *c = &l->cands[i];
    Lin row;
    if (!c->live || (cand_row(c, &row) && prove(row))) continue;
    i64 u = lub(&cur[c->v->id]);
    if (c->konst && !c->raised++ && u != INF && u > c->base.c) c->base.c = u;
    else c->live = false;
    l->dropped = true;
  }
}

// The variables assigned in an expression, and whether it returns to block `blk`.
static Var **scan_vars;
static int scan_n, *scan_seen, scan_now;
static Expr *scan_blk;
static bool scan_ret, scan_brk;
static void scan(Expr *e, int depth) {
  if (!e) return;
  if (e->kind == E_ASSIGN && scan_seen[e->var->id] != scan_now) scan_seen[e->var->id] = scan_now, scan_vars[scan_n++] = e->var;
  if (e->kind == E_RETURN && e->block == scan_blk) scan_ret = true;
  if (e->kind == E_BREAK && depth == 0) scan_brk = true;
  if (e->kind == E_LOOP) depth++;
  scan(e->a, depth), scan(e->b, depth), scan(e->c, depth);
  for (int i = 0; i < e->nargs; i++) scan(e->args[i], depth);
  for (int i = 0; i < e->narms; i++) scan(e->arms[i].body, depth);
}
static Var **scan_start(Expr *blk) {
  scan_vars = (Var **)alloc((int)((unsigned long)nfv * sizeof(Var *) / sizeof(Lin)) + 1);
  scan_n = 0, scan_now++, scan_blk = blk, scan_ret = scan_brk = false;
  return scan_vars;
}

static bool run(Expr *e, Lin *out);

// The atom just made is a field (or a constant) of which this is kept true.
static void keep(int x, Kept *f) {
  if (f->n == 1 && f->c[0].live) terms[x].ub = f->c[0].c;
  if (f->n != 2) return;
  Lin size = size_of(x), lo;
  if (size.n != 1 || !created) return;
  if (f->c[1].live && f->c[1].set) terms[size.at[0]].ub = f->c[1].c;
  if (f->c[0].live && f->c[0].set && f->c[0].c > terms[size.at[0]].lb) terms[size.at[0]].lb = f->c[0].c;
  (void)lo;
}

static Lin proj(int a, int field, int tag, Type *t, Type *of) {
  for (;;) {
    Term *x = &terms[a];
    if (x->kind == A_UPD) {
      if ((int)x->num == field) return lin_of(pool[x->args + 1]);
      a = pool[x->args];
    } else if (x->kind == A_CTOR && (int)x->num == tag && field < x->nargs) return lin_of(pool[x->args + field]);
    else break;
  }
  int x = term(A_PROJ, (u64)field << 8 | (u64)tag, NULL, 1, &a, NULL, type_ub(t));
  if (!created) return latom(x);
  keep(x, field_claims(of, tag, field, t));
  return latom(x);
}

static void bind(Pat *p, Lin v) {
  if (p->kind == P_VAR) cur[p->var->id] = v;
  else if (p->kind == P_INT) fact_le(v, lconst((i64)p->num), 0), fact_le(lconst((i64)p->num), v, 0);
  else if (p->kind == P_CTOR)
    for (int k = 0; k < p->nsub; k++) bind(p->sub[k], proj(atom_of(v), k, (int)p->num, p->sub[k]->type, p->type));
}
static void unbind(Pat *p) {
  if (p->kind == P_VAR) cur[p->var->id] = lconst(0);
  for (int k = 0; k < p->nsub; k++) unbind(p->sub[k]);
}
static bool irrefutable(Pat *p) {
  if (p->kind == P_INT) return false;
  if (p->kind == P_CTOR && ty_nctors(p->type) > 1) return false;
  for (int k = 0; k < p->nsub; k++)
    if (!irrefutable(p->sub[k])) return false;
  return true;
}

// Whether r <= max, tried first against smaller bounds: a large constant times the multipliers the
// elimination makes leaves 64 bits, and the step is then lost.
static bool below(Lin r, i64 max) {
  if (lub(&r) <= max) return true;
  return (max > 1ll << 32 && prove_le(r, lconst(1ll << 32), 0)) || (max > 1ll << 47 && prove_le(r, lconst(1ll << 47), 0)) ||
         prove_le(r, lconst(max), 0);
}
// A bound of a value: its atoms' bounds, or the first of `steps` the facts show (INF: none).
static i64 bound(Lin v, const i64 *steps, int n) {
  i64 u = lub(&v);
  for (int i = 0; u == INF && i < n; i++)
    if (prove_le(v, lconst(steps[i]), 0)) u = steps[i];
  return u;
}
static const i64 sizes[] = {255, 65535, 0xffffffffll, 1ll << 48}, counts[] = {7, 15, 31, 47, 61};

// An operation on numbers; `e` is checked where the operation is on Nat and can leave 64 bits.
static Lin arith(Expr *e, int op, Lin a, Lin b) {
  Type *t = ty_strip(e->type);
  bool nat = t->kind == K_NAT;
  i64 max = ty_bits(t) >= 63 ? BIG : (1ll << ty_bits(t)) - 1;
  Lin r;
  int k = !b.n && b.c >= 0 && (b.c < 62 || !nat) ? (int)(nat ? b.c : b.c % ty_bits(t)) : -1; // a shift by a known count
  if (k >= 62) k = -1;
  if (op == OP_SHL && k >= 0) op = OP_MUL, b = lconst(1ll << k);
  if (op == OP_SHR && k >= 0) op = OP_DIV, b = lconst(1ll << k);
  if (op == OP_ADD || (op == OP_MUL && (!a.n || !b.n))) {
    bool ok = op == OP_ADD ? ladd(&r, &a, 1, &b, 1) : !a.n ? ladd(&r, &b, a.c, &b, 0) : ladd(&r, &a, b.c, &a, 0);
    bool fits = ok && (lub(&r) <= max || (nat && below(r, max)));
    if (nat) mark(e, fits);
    if (ok && (nat || fits)) return r; // an operation on Nat that goes on did not wrap
  } else if (op == OP_MUL || op == OP_SHL) {
    i64 ua = nat ? bound(a, sizes, 4) : lub(&a), ub = !nat ? lub(&b) : op == OP_MUL ? bound(b, sizes, 4) : bound(b, counts, 5), u = INF;
    bool fits = ua != INF && (op == OP_MUL ? ub != INF && !mulov(ua, ub, &u) : ub < 62 && !mulov(ua, 1ll << ub, &u)) && u <= max;
    if (nat) mark(e, fits);
    int x = op_term(op, t, atom_of(a), atom_of(b), 0, 2);
    // x is shared by every path the same product is met on, but ua and ub may rest on the facts of this
    // one (bound() asks them): such a bound is a fact of this path, popped with it; only one that rests
    // on the operands' own bounds, true wherever they are, is kept on the term
    if (fits) {
      if (lub(&a) == ua && lub(&b) == ub) {
        if (created) terms[x].ub = u;
      } else
        fact_le(latom(x), lconst(u), 0);
    }
    return latom(x);
  } else if (op == OP_SUB) {
    if (!b.n && !b.c) return a;
    if (lsub(&r, a, b, 0) && prove(r)) return r;
    int x = op_term(op, t, atom_of(a), atom_of(b), 0, 2);
    if (created && nat && ladd(&r, &b, 1, &(Lin){0, 1, {x}, {1}}, 1)) // truncated: a - b <= x <= a
      def_le(x, latom(x), a, 0), def_le(x, a, r, 0), terms[x].ub = lub(&a);
    return latom(x);
  } else if ((op == OP_DIV || op == OP_MOD) && !b.n && b.c > 0) {
    if (!a.n) return lconst(op == OP_DIV ? a.c / b.c : a.c % b.c);
    if (op == OP_MOD && lub(&a) < b.c) return a;
    int x = op_term(op, t, atom_of(a), atom_of(b), 0, 2);
    Lin q = latom(x), bq;
    if (created && op == OP_MOD) def_le(x, q, a, 0), terms[x].ub = b.c - 1;
    if (created && op == OP_DIV && ladd(&bq, &q, b.c, &q, 0)) {
      def_le(x, bq, a, 0), def_le(x, a, bq, b.c - 1);
      terms[x].ub = lub(&a) == INF ? INF : lub(&a) / b.c;
    }
    return q;
  } else if (op == OP_DIV || op == OP_MOD || op == OP_SHR || op == OP_AND) {
    int x = op_term(op, t, atom_of(a), atom_of(b), 0, 2);
    if (created) {
      def_le(x, latom(x), a, 0); // x / 0 = 0 and x % 0 = x in Lean
      terms[x].ub = lub(&a);
      if (op == OP_AND) def_le(x, latom(x), b, 0), terms[x].ub = lub(&a) < lub(&b) ? lub(&a) : lub(&b);
    }
    if (op == OP_MOD && prove_le(lconst(1), b, 0)) fact_le(latom(x), b, -1);
    return latom(x);
  } else if (op == OP_OR || op == OP_XOR) {
    int x = op_term(op, t, atom_of(a), atom_of(b), 0, 2);
    i64 u = lub(&a) > lub(&b) ? lub(&a) : lub(&b), p = 1;
    while (p <= u && p < BIG) p <<= 1;
    if (created && u < BIG && p - 1 < terms[x].ub) terms[x].ub = p - 1;
    return latom(x);
  }
  if (nat && (op == OP_ADD || op == OP_MUL)) return latom(fresh(t));
  return latom(op_term(op, t, atom_of(a), atom_of(b), 0, 2));
}

static bool run_op(Expr *e, Lin *out) {
  int op = (int)e->num;
  Lin v[5] = {lconst(0), lconst(0), lconst(0), lconst(0), lconst(0)};
  int at[8];
  for (int i = 0; i < e->nargs; i++) {
    Lin x;
    if (!run(e->args[i], &x)) return false;
    if (i < 5) v[i] = x;
    if (i < 8) at[i] = atom_of(x);
  }
  Type *t = ty_strip(e->type), *t0 = e->nargs ? ty_strip(e->args[0]->type) : t;
  *out = lconst(0);
  switch (op) {
  case OP_ADD: case OP_SUB: case OP_MUL: case OP_DIV: case OP_MOD: case OP_AND: case OP_OR: case OP_XOR: case OP_SHL: case OP_SHR:
    *out = arith(e, op, v[0], v[1]);
    return true;
  case OP_CONV:
    if (ty_bits(t) >= ty_bits(t0) || lub(&v[0]) <= type_ub(t)) *out = v[0];
    else {
      *out = latom(op_term(op, t, at[0], 0, 0, 1));
      if (created) def_le(out->at[0], *out, v[0], 0);
    }
    return true;
  case OP_ARR_SIZE: case OP_BA_SIZE: *out = size_of(at[0]); return true;
  case OP_ARR_GET: case OP_BA_GET: case OP_ARR_SET: case OP_BA_SET:
    mark(e, e->kernel || prove_le(v[1], size_of(at[0]), -1));
    if (e->kernel) fact_le(v[1], size_of(at[0]), -1); // the source proves it, and Lean's kernel checked the proof
    *out = latom(op_term(op, t, at[0], at[1], at[2], e->nargs));
    return true;
  case OP_BA_PUTLE:
    mark(e, prove_le(v[1], size_of(at[0]), -(i64)e->num2));
    *out = latom(op_term(op, t, at[0], at[1], at[2], 3));
    return true;
  case OP_BA_LE:
    *out = latom(op_term(op, t, at[0], at[1], (int)e->num2, 3));
    if (created && e->num2 < 8) terms[out->at[0]].ub = (1ll << 8 * e->num2) - 1;
    return true;
  case OP_OPT_GET: {
    Term *x = &terms[at[0]];
    mark(e, x->kind == A_CTOR && x->num == 1);
    *out = proj(at[0], 0, 1, t, t0);
    return true;
  }
  case OP_PANIC:
    mark(e, unreachable());
    return false;
  case OP_HOT: *out = v[0]; return true;
  case OP_INTRIN: case OP_RTCALL: case OP_CPU: case OP_MULHI: case OP_FIELD6: case OP_FE25519:
  case OP_POINT: { // may read what is not a value: nothing is known of the result
    *out = latom(fresh(t));
    open_type(t);
    if (op == OP_FIELD6) { // but that it is six words
      Lin size = size_of(out->at[0]), r = lconst(6);
      fact_le(size, r, 0), fact_le(r, size, 0);
      return true;
    }
    const char *f = op == OP_RTCALL ? e->fn->name : "";
    bool from = e->nargs && is_arr(e->args[0]->type);
    if (!is_arr(t) || (!from && f != intern("Rt.baZeroed") && f != intern("Rt.baNew") && f != intern("Rt.baEmpty"))) return true;
    // but the runtime's functions on byte arrays give arrays of known sizes
    Lin size = size_of(out->at[0]), s0 = from ? size_of(at[0]) : lconst(0), r;
    if (f == intern("Rt.baEmpty") || f == intern("Rt.baNew")) r = lconst(0);
    else if (f == intern("Rt.baZeroed")) r = v[0];
    else if (f == intern("Rt.baPush16") || f == intern("Rt.baPush32") || f == intern("Rt.baPush64"))
      r = s0, r.c += f == intern("Rt.baPush16") ? 2 : f == intern("Rt.baPush32") ? 4 : 8;
    else if (f == intern("Rt.baPushZeros") && ladd(&r, &s0, 1, &v[1], 1)) ;
    else if (f == intern("Rt.baAppend") && is_arr(e->args[1]->type) && (r = size_of(at[1]), ladd(&r, &s0, 1, &r, 1))) ;
    else if (f == intern("Rt.baExtract")) { // the bytes from v[1] up to v[2], as far as there are any
      fact_le(size, s0, 0);
      if (!prove_le(v[1], v[2], 0)) return true;
      if (!lsub(&r, v[2], v[1], 0)) return true;
      if (!prove_le(v[2], s0, 0)) {
        fact_le(size, r, 0);
        return true;
      }
    } else if (f == intern("Rt.baCopySlice") && e->nargs == 5) {
      // v[4] bytes of the first array from v[1], put over the third's from v[3]: where all of them are
      // there to copy, the result is as long as the third, or ends where the copy does if that is later
      Lin end;
      s0 = size_of(at[2]);
      if (!ladd(&end, &v[3], 1, &v[4], 1) || !prove_le(v[3], s0, 0)) return true;
      if (!ladd(&r, &v[1], 1, &v[4], 1) || !prove_le(r, size_of(at[0]), 0)) return true;
      if (prove_le(end, s0, 0)) r = s0;
      else if (prove_le(s0, end, 0)) r = end;
      else return true;
    } else return true;
    fact_le(size, r, 0), fact_le(r, size, 0);
    return true;
  }
  case OP_VEC: { // the slots it names must lie in the array
    int which = (int)e->num2, n = e->nargs - 1;
    if (which == V_SET32 || which == V_ROR32 || which == V_SRL64 || which == V_SLL64 || which == V_XORROR32 || which == V_SHUF128) n--;
    u64 last = 0;
    for (int i = 1; i <= n; i++)
      if (e->args[i]->kind == E_INT && e->args[i]->num > last) last = e->args[i]->num;
    mark(e, last <= 4096 && prove_le(lconst(64 * ((i64)last + 1)), size_of(at[0]), 0));
    *out = latom(term(A_OP, (u64)op, e, 1, at, NULL, INF)); // the array, as long as it was
    return true;
  }
  case OP_LNOT: case OP_EQ: case OP_NE: case OP_LT: case OP_LE: case OP_GT: case OP_GE:
    if (op != OP_LNOT && !is_num(t0)) {
      *out = latom(fresh(t));
      return true;
    }
    // falls through
  default:
    if (e->nargs > 3) *out = latom(fresh(t));
    else *out = latom(op_term(op, t, at[0], at[1], at[2], e->nargs));
    return true;
  }
}

// The values of the variables `vs` (those a piece of code can assign), set aside and put back.
static Lin *save_some(Var **vs, int n) {
  Lin *m = alloc(n + 1);
  for (int i = 0; i < n; i++) m[i] = cur[vs[i]->id];
  return m;
}
static void restore_some(Var **vs, int n, Lin *m) {
  for (int i = 0; i < n; i++) cur[vs[i]->id] = m[i];
}

static bool run_if(Expr *e, Lin *out) {
  Lin c, vb = lconst(0), vc = lconst(0);
  if (!run(e->a, &c)) return false;
  int f0 = nfacts, a0 = asp, nt, ne;
  Var **vs = scan_start(NULL); // only what the branches assign can differ after them
  scan(e->b, 0), scan(e->c, 0);
  int nv = scan_n;
  Lin *m0 = save_some(vs, nv);
  assume(c, true);
  if (!run(e->b, &vb)) { // only the other branch goes on
    pop(f0), restore_some(vs, nv, m0), asp = a0;
    assume(c, false);
    return e->c ? run(e->c, out) : true;
  }
  Lin *st = segment(f0, &nt), *mt = save_some(vs, nv);
  pop(f0), restore_some(vs, nv, m0);
  assume(c, false);
  if (e->c && !run(e->c, &vc)) {
    pop(f0), again(st, nt), restore_some(vs, nv, mt), asp = a0;
    *out = vb;
    return true;
  }
  Lin *se = segment(f0, &ne), *me = save_some(vs, nv);
  pop(f0);
  // Where the branches left a variable with two values it gets a new one, of which is known what
  // each branch knew of its own value against the other's.
  Type *rt = ty_strip(e->type);
  int nd = 0;
  Lin *xs = alloc(2 * nv + 2), *js = alloc(nv + 1);
  bool *known = (bool *)alloc(nv / 4 + 2);
  for (int i = -1; i < nv; i++) {
    Lin x = i < 0 ? vb : mt[i], y = i < 0 ? vc : me[i];
    Type *ty = i < 0 ? rt : vs[i]->type;
    Lin *to = i < 0 ? out : &cur[vs[i]->id];
    if (leq(&x, &y)) {
      *to = x;
      continue;
    }
    Lin j = latom(i < 0 && rt->kind == K_BOOL ? term(A_ITE, 0, NULL, 3, (int[]){atom_of(c), atom_of(x), atom_of(y)}, NULL, 1) : fresh(ty));
    *to = j;
    if (!measure(ty, x, &xs[2 * nd]) || !measure(ty, y, &xs[2 * nd + 1]) || !measure(ty, j, &js[nd])) continue;
    Lin *mx = &xs[2 * nd], *my = &xs[2 * nd + 1], mj = js[nd];
    if (!(i < 0 && rt->kind == K_BOOL) && mj.n == 1 && mj.k[0] == 1 && !mj.c) { // it lies within what either branch gave
      Term *t = &terms[mj.at[0]];
      i64 hi = lub(mx) > lub(my) ? lub(mx) : lub(my), lo = llb(mx) < llb(my) ? llb(mx) : llb(my);
      if (hi < t->ub) t->ub = hi;
      if (lo > t->lb) t->lb = lo;
    }
    nd++;
  }
  for (int side = 0; side < 2 && nd; side++) {
    again(side ? se : st, side ? ne : nt);
    for (int i = 0; i < nd; i++) {
      Lin mine = xs[2 * i + side], other = xs[2 * i + 1 - side];
      known[4 * i + 2 * side] = prove_le(mine, other, 0), known[4 * i + 2 * side + 1] = prove_le(other, mine, 0);
    }
    pop(f0);
  }
  for (int i = 0; i < nd; i++)
    for (int side = 0; side < 2; side++) {
      Lin other = xs[2 * i + 1 - side];
      if (known[4 * i + 2 * side]) fact_le(js[i], other, 0);
      if (known[4 * i + 2 * side + 1]) fact_le(other, js[i], 0);
    }
  asp = a0;
  return true;
}

static bool run_loop(Expr *e) {
  int a0 = asp, f0 = nfacts;
  Var **vars = scan_start(NULL);
  scan(e->a, 0), scan(e->b, 0), scan(e->c, 0);
  int nv = scan_n, nc = 0, nums[6], nn = 0;
  bool breaks = scan_brk;
  Cand *cands = (Cand *)alloc((int)((unsigned long)(3 * nv + 32) * sizeof(Cand) / sizeof(Lin)) + 1);
  for (int i = 0; i < nv; i++) {
    Lin base;
    if (!measure(vars[i]->type, cur[vars[i]->id], &base)) continue;
    for (int k = 0; k < 2; k++) cands[nc++] = (Cand){k, vars[i], NULL, base, true, true, false, 0};
    if (!is_arr(vars[i]->type) && lub(&base) != INF) cands[nc++] = (Cand){1, vars[i], NULL, lconst(lub(&base)), true, true, true, 0};
    if (nn < 6) nums[nn++] = i;
  }
  for (int i = 0; i < nn; i++)
    for (int j = i + 1; j < nn; j++) {
      Lin base, other;
      measure(vars[nums[i]]->type, cur[vars[nums[i]]->id], &base), measure(vars[nums[j]]->type, cur[vars[nums[j]]->id], &other);
      if (!ladd(&base, &base, 1, &other, -1)) continue;
      for (int k = 0; k < 2; k++) cands[nc++] = (Cand){k, vars[nums[i]], vars[nums[j]], base, true, true, false, 0};
    }
  Loop l = {e, cands, nc, false, false, false, loop};
  Lin *m0 = save(), *mh = NULL, c, x;
  bool rec = recording, ends = true;
  int fh = f0;
  for (;;) { // the last time round is the one that counts
    recording = l.last && rec;
    restore(m0), pop(f0);
    for (int i = 0; i < nv; i++) cur[vars[i]->id] = latom(fresh(vars[i]->type));
    for (int i = 0; i < nc; i++) {
      Cand *cd = &cands[i];
      Lin mv;
      if (!cd->live || !measure(cd->v->type, cur[cd->v->id], &mv)) continue;
      bool plain = mv.n == 1 && mv.k[0] == 1 && !mv.c && !cd->u;
      Term *t = &terms[plain ? mv.at[0] : 0];
      // what the value was before the loop bounds it in every turn, without a chain of facts back there
      if (plain && cd->kind == 0 && llb(&cd->base) > t->lb) t->lb = llb(&cd->base);
      if (plain && cd->kind == 1 && lub(&cd->base) < t->ub) t->ub = lub(&cd->base);
      if (!cd->konst && cand_row(cd, &x)) fact(x);
    }
    mh = save(), fh = nfacts;
    l.dropped = false;
    loop = &l;
    ends = !e->a || run(e->a, &c);
    if (ends && e->a) assume(c, true);
    if (ends && run(e->b, &x) && (!e->c || run(e->c, &x))) turn_end(&l);
    loop = l.up;
    if (l.last) break;
    if (!l.dropped) l.last = true;
  }
  recording = rec;
  if (!breaks) { // left only where the condition fails, with what was true at the top
    if (!e->a || !ends) return false;
    restore(mh), pop(fh);
    recording = false;
    run(e->a, &c);
    recording = rec;
    assume(c, false);
  } else { // or from a break: what held at every one of them and at the top
    restore(m0), pop(f0);
    for (int i = 0; i < nv; i++) cur[vars[i]->id] = latom(fresh(vars[i]->type));
    for (int i = 0; i < nc; i++)
      if (cands[i].live && cands[i].exits && cand_row(&cands[i], &x)) fact(x);
  }
  asp = a0;
  return true;
}

static bool run_match(Expr *e, Lin *out) {
  int f0 = nfacts, a0 = asp, fell = 0, ns = 0;
  Lin *m0 = save(), *seg = NULL, *m1 = NULL, v, v1 = lconst(0);
  bool differ = false;
  for (int a = 0; a < e->narms; a++) {
    Arm *arm = &e->arms[a];
    restore(m0), pop(f0);
    for (int i = 0; i < arm->npats; i++) bind(arm->pats[i], cur[e->args[i]->var->id]);
    bool ok = run(arm->body, &v);
    for (int i = 0; i < arm->npats; i++) unbind(arm->pats[i]);
    if (!ok) continue;
    if (!fell++) seg = segment(f0, &ns), m1 = save(), v1 = v;
    else {
      for (int i = 0; i < nfv; i++)
        if (!leq(&m1[i], &cur[i])) m1[i].n = -1; // two values: nothing is known
      if (!leq(&v, &v1)) differ = true;
    }
  }
  Arm *end = &e->arms[e->narms - 1];
  bool total = true;
  for (int i = 0; i < end->npats; i++) total = total && irrefutable(end->pats[i]);
  if (!total && end->npats == 1) { // or every constructor has an arm that takes all of it
    u64 seen = 0;
    for (int a = 0; a < e->narms; a++) {
      Pat *p = e->arms[a].pats[0];
      bool all = p->kind == P_INT || p->kind == P_CTOR;
      for (int k = 0; all && k < p->nsub; k++) all = irrefutable(p->sub[k]);
      if (all && p->num < 64) seen |= 1ull << p->num;
    }
    int nc = ty_nctors(end->pats[0]->type);
    total = nc > 0 && nc < 64 && seen == (1ull << nc) - 1;
  }
  mark(e, total);
  pop(f0);
  if (!fell) return false;
  restore(m1);
  if (fell == 1) again(seg, ns);
  for (int i = 0; i < nfv; i++)
    if (cur[i].n < 0) cur[i] = latom(fresh(fvars[i]->type));
  *out = differ ? latom(fresh(e->type)) : v1;
  asp = a0;
  return true;
}

// Walks `e`; false if control does not come out of it. `out` is its value.
static bool run(Expr *e, Lin *out) {
  Lin x;
  *out = lconst(0);
  switch (e->kind) {
  case E_INT:
    *out = e->num < (u64)BIG ? lconst((i64)e->num) : latom(term(A_STR, e->num, e->type, 0, NULL, NULL, INF));
    return true;
  case E_STR: *out = latom(term(A_STR, e->num, NULL, 0, NULL, NULL, INF)); return true;
  case E_UNIT: return true;
  case E_GLOBAL:
    *out = latom(term(A_GLOBAL, 0, e->glob, 0, NULL, NULL, type_ub(e->type)));
    if (created) keep(out->at[0], field_claims((Type *)e->glob, -1, 0, e->type));
    return true;
  case E_LOCAL: *out = cur[e->var->id]; return true;
  case E_LET:
    if (!run(e->a, &x)) return false;
    cur[e->var->id] = x;
    if (!run(e->b, out)) return false;
    cur[e->var->id] = lconst(0);
    return true;
  case E_ASSIGN:
    if (!run(e->a, &x)) return false;
    cur[e->var->id] = x;
    return true;
  case E_SEQ:
    for (int i = 0; i < e->nargs; i++)
      if (!run(e->args[i], out)) return false;
    return true;
  case E_IF: return run_if(e, out);
  case E_LOOP: return run_loop(e);
  case E_MATCH: return run_match(e, out);
  case E_BREAK:
    for (int i = 0; loop->last && i < loop->ncands; i++)
      if (loop->cands[i].live && !(cand_row(&loop->cands[i], &x) && prove(x))) loop->cands[i].exits = false;
    return false;
  case E_CONTINUE: {
    int f = nfacts, a0 = asp;
    Lin *m = save();
    Loop *l = loop;
    if (!l->e->c || run(l->e->c, &x)) turn_end(l);
    restore(m), pop(f), asp = a0;
    return false;
  }
  case E_RETURN:
    if (run(e->a, &x) && e->block == top) leave(x);
    return false;
  case E_BLOCK: {
    int a0 = asp, f0 = nfacts;
    Loop *l = loop;
    loop = NULL;
    Var **vars = scan_start(e);
    scan(e->a, 0);
    int nv = scan_n;
    bool returns = scan_ret, ok = run(e->a, out);
    loop = l;
    if (e == top) {
      if (ok) leave(*out);
    } else if (returns) { // left from several places: nothing is known of what it changed or of its value
      // nor anything learned on the way to its end: a `return` before it left with less known (after
      // `if n >= 256 then return 0`, the end knows n < 256, but what follows the block does not)
      pop(f0);
      for (int i = 0; i < nv; i++) cur[vars[i]->id] = latom(fresh(vars[i]->type));
      *out = latom(fresh(e->type));
    }
    asp = a0;
    return ok || returns;
  }
  case E_CALL: {
    int a0 = asp, np = e->nargs;
    Lin *m = alloc(np + 1);
    for (int i = 0; i < np; i++) {
      if (!run(e->args[i], &x)) return false;
      if (!measure(e->args[i]->type, x, &m[i])) m[i] = lconst(0);
    }
    *out = latom(fresh(e->type));
    struct Contract *c = e->fn->contract;
    if (c && np == e->fn->nparams) {
      claims_check(c->pre, c->npre, m, &c->pre_ver);
      if (c->npost && measure(e->type, *out, &m[np])) claims_assume(c->post, c->npost, m);
    } else open_type(e->type);
    asp = a0;
    return true;
  }
  case E_CTOR: case E_ARRLIT: {
    int a0 = asp, *at = (int *)alloc(e->nargs / 16 + 1);
    for (int i = 0; i < e->nargs; i++) {
      if (!run(e->args[i], &x)) return false;
      at[i] = atom_of(x);
      if (e->kind == E_CTOR) field_check(e->type, (int)e->num, i, e->args[i]->type, x);
    }
    *out = latom(term(e->kind == E_CTOR ? A_CTOR : A_ARRLIT, e->num, e->type, e->nargs, at, NULL, INF));
    asp = a0;
    return true;
  }
  case E_PROJ:
    if (!run(e->a, &x)) return false;
    *out = proj(atom_of(x), (int)e->num, (int)e->num2, e->type, e->a->type);
    return true;
  case E_UPDATE: {
    if (!run(e->a, out)) return false;
    for (int i = 0; i < e->nargs; i++) {
      if (!run(e->args[i], &x)) return false;
      field_check(e->type, 0, e->fields[i], e->args[i]->type, x);
      *out = latom(term(A_UPD, (u64)e->fields[i], NULL, 2, (int[]){atom_of(*out), atom_of(x)}, NULL, INF));
    }
    return true;
  }
  case E_OP: return run_op(e, out);
  }
  fatal("internal: prove: unknown node %d", e->kind);
}

// ------------------------------------------------------------ the outcome
static int check_kind(Expr *e) {
  if (e->kind == E_MATCH) return 3;
  if (e->kind != E_OP) return -1;
  bool nat = ty_strip(e->type)->kind == K_NAT;
  switch (e->num) {
  case OP_ARR_GET: case OP_BA_GET: case OP_ARR_SET: case OP_BA_SET: case OP_BA_PUTLE: case OP_VEC: return 0;
  case OP_ADD: case OP_MUL: case OP_SHL: return nat ? 1 : -1;
  case OP_OPT_GET: return 2;
  case OP_PANIC: return 4;
  }
  return -1;
}
static const char *kind_names[] = {"index within bounds", "Nat within 64 bits", "Option.get! on some", "match complete", "panic! not reached"};

static void tally(Expr *e, const char *name, const char *file) {
  if (!e) return;
  int k = check_kind(e);
  if (k >= 0) {
    prove_total[k]++;
    if (k == 3 && e->safe == 1) e->kernel = true; // Lean refuses a match that misses a case, and its kernel checks the match it builds
    if (e->kernel) prove_kernel[k]++;
    bool kernel_owed = false;
    for (int i = 0; k <= 1 && !e->kernel && i < nopt_kernel; i++) kernel_owed = kernel_owed || str_starts(name, opt_kernel[i]);
    if (kernel_owed && (k == 0 || e->safe != 1)) { // a bound Lean's kernel should have checked, or a sum leanc could not show
      prove_missed++;
      Buf b = {0};
      buf_fmt(&b, "%s:%d: not proven by Lean's kernel: %s (in %s)\n", file, e->line, kind_names[k], name);
      plat_write(2, b.p, b.len);
    }
    if (e->safe == 1 || e->kernel) prove_done[k]++;
    else {
      bool must = false;
      for (int i = 0; i < nopt_proven; i++) must = must || str_starts(name, opt_proven[i]);
      if (must) prove_missed++;
      if (must || (opt_unproven && str_starts(name, opt_unproven))) {
        Buf b = {0};
        buf_fmt(&b, "%s:%d: not proven: %s (in %s)\n", file, e->line, kind_names[k], name);
        plat_write(2, b.p, b.len);
      }
    }
  }
  tally(e->a, name, file), tally(e->b, name, file), tally(e->c, name, file);
  for (int i = 0; i < e->nargs; i++) tally(e->args[i], name, file);
  for (int i = 0; i < e->narms; i++) tally(e->arms[i].body, name, file);
}

static void clear(Expr *e) {
  if (!e) return;
  e->safe = 0;
  clear(e->a), clear(e->b), clear(e->c);
  for (int i = 0; i < e->nargs; i++) clear(e->args[i]);
  for (int i = 0; i < e->narms; i++) clear(e->arms[i].body);
}

static void walk_body(Func *f, Expr *body, Var **vars, int nvars, Global *g) {
  nterms = 1, npool = nlins = ndefs = nfacts = dead = asp = 0;
  memset(buckets, 0, sizeof buckets);
  fvars = vars, nfv = nvars;
  cur = alloc(nvars + 1);
  scan_seen = xalloc((u64)(nvars + 1) * sizeof(int));
  curf = f, curg = g, top = body->kind == E_BLOCK ? body : NULL, walk_id++;
  pm = alloc((f ? f->nparams : 0) + 1);
  for (int i = 0; i < nvars; i++) {
    cur[i] = vars[i]->is_param ? latom(fresh(vars[i]->type)) : lconst(0);
    if (f && vars[i]->is_param && !measure(vars[i]->type, cur[i], &pm[vars[i]->slot])) pm[vars[i]->slot] = lconst(0);
  }
  if (f && f->contract) claims_assume(f->contract->pre, f->contract->npre, pm);
  loop = NULL, recording = true;
  clear(body);
  Lin out;
  if (run(body, &out) && !top) leave(out);
}

// The functions an expression calls; one reached other than by a call (the runtime's, from the code
// the compiler emits) can be handed anything, so nothing is claimed of its arguments.
static void callees(Expr *e, Func ***list, int *n, int *cap) {
  if (!e) return;
  if (e->fn && e->kind != E_CALL && e->fn->contract) e->fn->contract->npre = 0;
  if (e->fn && e->kind == E_CALL && list) {
    GROW(*list, *n, *cap);
    (*list)[(*n)++] = e->fn;
  }
  callees(e->a, list, n, cap), callees(e->b, list, n, cap), callees(e->c, list, n, cap);
  for (int i = 0; i < e->nargs; i++) callees(e->args[i], list, n, cap);
  for (int i = 0; i < e->narms; i++) callees(e->arms[i].body, list, n, cap);
}

static void contract(Func *f) {
  struct Contract *c = f->contract = xalloc(sizeof *c);
  int np = f->nparams;
  Type *rt = ty_strip(f->ret);
  c->pre = xalloc(64 * sizeof(Claim)), c->post = xalloc(32 * sizeof(Claim));
#define PRE(...) if (c->npre < 64) c->pre[c->npre++] = (Claim){__VA_ARGS__, .live = true}
#define POST(...) if (c->npost < 32) c->post[c->npost++] = (Claim){__VA_ARGS__, .live = true}
  for (int i = 0; i < np; i++) {
    Type *t = ty_strip(f->ptypes[i]);
    if (is_arr(t)) {
      PRE(K_LO, 1, {i}, {1});
      PRE(K_HI, 1, {i}, {-1});
    }
    if (!ty_is_int(t)) continue;
    if (type_ub(t) == INF) PRE(K_LADDER, 1, {i}, {-1}, ladder[0]);
    for (int j = 0; j < np; j++) {
      if (!is_arr(f->ptypes[j])) continue;
      PRE(K_REL, 2, {j, i}, {1, -1}, -1); // an index into it
      PRE(K_REL, 2, {j, i}, {1, -1}, 0);  // a place in it, the end included
      for (int r = i + 1; r < np; r++)
        if (ty_is_int(f->ptypes[r])) PRE(K_REL, 3, {j, i, r}, {1, -1, -1}, 0); // a stretch of it
    }
  }
  if (ty_is_int(rt)) {
    if (type_ub(rt) == INF) POST(K_LADDER, 1, {np}, {-1}, ladder[0]);
    for (int j = 0; j < np; j++) {
      if (is_arr(f->ptypes[j])) POST(K_REL, 2, {j, np}, {1, -1}, -1);
      if (is_arr(f->ptypes[j]) || ty_is_int(f->ptypes[j])) POST(K_REL, 2, {j, np}, {1, -1}, 0);
    }
  } else if (is_arr(rt)) {
    POST(K_LO, 1, {np}, {1});
    POST(K_HI, 1, {np}, {-1});
    for (int j = 0; j < np; j++)
      if (is_arr(f->ptypes[j]) || ty_is_int(f->ptypes[j])) {
        POST(K_REL, 2, {np, j}, {1, -1}, 0);
        POST(K_REL, 2, {j, np}, {1, -1}, 0);
      }
  }
  if (f->name == intern("main") || str_starts(f->name, "Rt.")) c->npre = 0;
}

// The functions code can still reach once inlining is done: from main, the runtime and the constants.
static void reach(Expr *e) {
  if (!e) return;
  if (e->fn && !e->fn->reached) {
    e->fn->reached = true;
    reach(e->fn->body);
  }
  reach(e->a), reach(e->b), reach(e->c);
  for (int i = 0; i < e->nargs; i++) reach(e->args[i]);
  for (int i = 0; i < e->narms; i++) reach(e->arms[i].body);
}

// Inside an index that Lean's kernel proved below an array's size, every sum and product on the way down
// from the index (through sums and products only) is at most the index: no larger than an array can be.
static void below_index(Expr *e) {
  if (e->kind != E_OP || ty_strip(e->type)->kind != K_NAT || (e->num != OP_ADD && e->num != OP_MUL)) return;
  e->kernel = true;
  below_index(e->args[0]), below_index(e->args[1]);
}
static void kernel_sums(Expr *e) {
  if (!e) return;
  if (e->kind == E_OP && e->kernel && (e->num == OP_ARR_GET || e->num == OP_BA_GET || e->num == OP_ARR_SET || e->num == OP_BA_SET))
    below_index(e->args[1]);
  kernel_sums(e->a), kernel_sums(e->b), kernel_sums(e->c);
  for (int i = 0; i < e->nargs; i++) kernel_sums(e->args[i]);
  for (int i = 0; i < e->narms; i++) kernel_sums(e->arms[i].body);
}

void prove_program(void) {
  for (int i = 0; i < nwork; i++) kernel_sums(work[i]->body);
  for (int i = 0; i < ngwork; i++) kernel_sums(gwork[i]->init);
  arena = xalloc((u64)(1 << 21) * sizeof(Lin));
  for (int i = 0; i < nwork; i++)
    if (!work[i]->reached && (work[i]->name == intern("main") || str_starts(work[i]->name, "Rt.")))
      work[i]->reached = true, reach(work[i]->body);
  for (int i = 0; i < ngwork; i++) reach(gwork[i]->init);
  GROW(terms, nterms, capterms);
  if (!opt_whole) { // each function by itself, once
    for (int i = 0; i < nwork; i++)
      if (work[i]->body) walk_body(work[i], work[i]->body, work[i]->vars, work[i]->nvars, NULL);
    for (int i = 0; i < ngwork; i++) walk_body(NULL, gwork[i]->init, gwork[i]->vars, gwork[i]->nvars, gwork[i]);
  }
  for (int i = 0; opt_whole && i < nwork; i++)
    if (work[i]->body) contract(work[i]);
  for (int i = 0; opt_whole && i < nwork; i++) {
    int cap = 0;
    if (work[i]->body) callees(work[i]->body, &work[i]->contract->callees, &work[i]->contract->ncallees, &cap);
  }
  for (int i = 0; opt_whole && i < ngwork; i++) callees(gwork[i]->init, NULL, NULL, NULL);
  for (int before = -1; opt_whole;) {
    if (before == bumps) { // the sizes have settled: now every claim is held to every caller and return
      if (strict) break;
      strict = true;
      for (int i = 0; i < nwork; i++)
        if (work[i]->body) work[i]->contract->walked = false;
    }
    before = bumps, nrounds++;
    for (int i = 0; i < nwork; i++) {
      Func *f = work[i];
      struct Contract *c = f->contract;
      if (!f->body) continue;
      long sum = 0, kept = 0;
      int pre = c->pre_ver;
      for (int k = 0; k < c->nkept; k++) kept += c->kept[k]->ver;
      for (int k = 0; k < c->ncallees; k++)
        if ((*(c->callees + k))->contract) sum += (*(c->callees + k))->contract->post_ver;
      if (c->walked && pre == c->seen_pre && sum == c->seen_sum && kept == c->seen_kept) continue;
      c->nkept = 0, c->seen_kept = 0;
      walk_body(f, f->body, f->vars, f->nvars, NULL), nwalks++;
      c->walked = true, c->seen_pre = pre, c->seen_sum = sum;
    }
    for (int i = 0; i < ngwork; i++) walk_body(NULL, gwork[i]->init, gwork[i]->vars, gwork[i]->nvars, gwork[i]);
  }
  if (opt_verbose && opt_whole) {
    Buf b = {0};
    buf_fmt(&b, "leanc: prover: %d walks of %d functions in %d rounds\n", nwalks, nwork, nrounds);
    plat_write(2, b.p, b.len);
  }
  for (int i = 0; i < nwork; i++) // a function every use of which was inlined has no code that runs
    if (work[i]->body && work[i]->reached) tally(work[i]->body, work[i]->name, work[i]->node ? work[i]->node->file : "");
  for (int i = 0; i < ngwork; i++) tally(gwork[i]->init, gwork[i]->name, gwork[i]->node ? gwork[i]->node->file : "");
}
