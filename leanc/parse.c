// Parser for the Lean 4 subset: tokens -> AST.
//
// Lean's grammar is whitespace-sensitive in exactly one way that matters
// here: the "position" rule. A token can only continue the current
// application as an argument if its column is strictly greater than the
// column saved by the enclosing `let` / do-statement / command. That is
// what lets
//
//     let y := f x
//     g y
//
// parse as two things instead of `f x g y`. We track that column in
// `pos_col`; brackets reset it, exactly like Lean's `withoutPosition`.
#include "leanc.h"

typedef struct {
  const char *file;
  Token *toks;
  int pos;
  int pos_col;  // arguments must start at col > pos_col
  bool no_do;   // `do` may not start a trailing argument (for/while headers)
  const char *ns;
  const char **opens;
  int nopens;
} P;

static const char *S(const char *s) { return intern(s); }

// ---------------------------------------------------------- unused variables
// Official Lean's linter (Lean/Linter/UnusedVariables.lean) warns about a variable no identifier refers to.
// The parser records, for each `def`, the variables it binds: every name, where in the token stream it is
// bound, and the tokens it is in scope over (`lint_report` then looks for a reference among them).
enum { B_PARAM, B_PROOF_PARAM, B_BODY };
typedef struct {
  int tok, from, to, kind; // `to` < 0: the scope is still open
  bool used;
} Binder;
typedef struct LintDef {
  const char *file;
  Token *toks;
  int start, body, end; // the def's first token, its body's first token, the token after it
  bool auto_index;      // the body has an `a[i]` whose proof the official toolchain finds by a tactic
  Binder *b;
  int nb, cap;
  struct LintDef *next;
} LintDef;
static LintDef *lint_defs, *lint_last, *lint_cur;
static bool lint_auto_index;
static const char **lint_autoparam; // functions with a parameter `(h : P := by tac)`: a call runs a tactic
static int nlint_autoparam, cap_lint_autoparam;

static int lint_bind(P *p, Token *t, int kind) {
  LintDef *d = lint_cur;
  if (!d || p->toks != d->toks || t->kind != T_IDENT || t->text[0] == '_') return -1;
  for (const char *s = t->text; *s; s++)
    if (*s == '.') return -1; // a constructor or a constant in a pattern, not a variable
  if (d->nb == d->cap) {
    int cap = d->cap ? d->cap * 2 : 16;
    Binder *nb = xalloc(sizeof(Binder) * (u64)cap);
    memcpy(nb, d->b, sizeof(Binder) * (u64)d->nb);
    d->b = nb;
    d->cap = cap;
  }
  d->b[d->nb] = (Binder){(int)(t - p->toks), -1, -1, kind, false};
  return d->nb++;
}
static int lint_mark(void) { return lint_cur ? lint_cur->nb : 0; }
// The binders recorded since `mark` whose scope has no start yet are in scope from token `from` on; those
// whose scope has no end yet, up to token `to`.
static void lint_from(int mark, int from) {
  for (int i = mark; lint_cur && i < lint_cur->nb; i++)
    if (lint_cur->b[i].from < 0) lint_cur->b[i].from = from;
}
static void lint_to(int mark, int to) {
  for (int i = mark; lint_cur && i < lint_cur->nb; i++)
    if (lint_cur->b[i].to < 0) lint_cur->b[i].to = to;
}

static Token *peek(P *p) { return &p->toks[p->pos]; }
static Token *peek2(P *p) { return peek(p)->kind == T_EOF ? peek(p) : &p->toks[p->pos + 1]; }
static Token *next(P *p) {
  Token *t = &p->toks[p->pos];
  if (t->kind != T_EOF) p->pos++;
  return t;
}
static bool tok_is(Token *t, int kind, const char *text) { return t->kind == kind && t->text == S(text); }
static bool is_sym(P *p, const char *s) { return tok_is(peek(p), T_SYM, s); }
static bool is_kw(P *p, const char *s) { return tok_is(peek(p), T_KW, s); }

static const char *tok_desc(Token *t) {
  switch (t->kind) {
  case T_EOF: return "end of file";
  case T_NUM: return "number";
  case T_STR: case T_INTERP: return "string";
  case T_CHAR: return "character";
  case T_DOTID: return fmt(".%s", t->text);
  case T_DOTNUM: return "tuple projection";
  default: return fmt("'%s'", t->text);
  }
}

static void err(P *p, Token *t, const char *msg) {
  fatal_at(p->file, t->line, t->col, "%s (at %s)", msg, tok_desc(t));
}

static bool accept_sym(P *p, const char *s) {
  if (is_sym(p, s)) {
    next(p);
    return true;
  }
  return false;
}
static bool accept_kw(P *p, const char *s) {
  if (is_kw(p, s)) {
    next(p);
    return true;
  }
  return false;
}
static Token *expect_sym(P *p, const char *s) {
  if (!is_sym(p, s)) err(p, peek(p), fmt("expected '%s'", s));
  return next(p);
}
static Token *expect_kw(P *p, const char *s) {
  if (!is_kw(p, s)) err(p, peek(p), fmt("expected '%s'", s));
  return next(p);
}
static const char *expect_ident(P *p) {
  if (peek(p)->kind != T_IDENT) err(p, peek(p), "expected identifier");
  return next(p)->text;
}

static Node *mk(P *p, int kind, Token *at) {
  Node *n = xalloc(sizeof(Node));
  n->kind = kind;
  n->line = at->line;
  n->col = at->col;
  n->file = p->file;
  return n;
}

typedef struct {
  Node **v;
  int n, cap;
} Vec;
static void vpush(Vec *v, Node *x) {
  if (v->n == v->cap) {
    int cap = v->cap ? v->cap * 2 : 4;
    Node **nv = xalloc(sizeof(Node *) * (u64)cap);
    memcpy(nv, v->v, sizeof(Node *) * (u64)v->n);
    v->v = nv;
    v->cap = cap;
  }
  v->v[v->n++] = x;
}

static Node *parse_expr(P *p, int minprec);
static Node *parse_block(P *p, Token *intro);
static Node *parse_stmt(P *p);
static Node *parse_type(P *p);

// ------------------------------------------------------------------- types
static bool is_generic_type(const char *name) {
  return name == S("Array") || name == S("Option") || name == S("IO") || name == S("List");
}

static Node *parse_type_atom(P *p) {
  Token *t = peek(p);
  if (accept_sym(p, "(")) {
    int save = p->pos_col;
    p->pos_col = -1;
    Node *n = parse_type(p);
    expect_sym(p, ")");
    p->pos_col = save;
    return n;
  }
  if (t->kind != T_IDENT) err(p, t, "expected a type");
  next(p);
  Node *n = mk(p, N_TYNAME, t);
  n->name = t->text;
  return n;
}

static Node *parse_type(P *p) {
  Node *n = parse_type_atom(p);
  if (n->kind == N_TYNAME && n->n == 0 && n->name == S("Vector")) { // Vector α n: an array of n, the length for proofs
    Vec args = {0};
    vpush(&args, parse_type_atom(p));
    n->list = args.v;
    n->n = args.n;
    Token *len = next(p); // the length: a number, a name, or an expression in parentheses
    if (len->kind == T_SYM && len->text == S("(")) {
      for (int depth = 1; depth && peek(p)->kind != T_EOF;) {
        Token *t = next(p);
        if (t->kind == T_SYM && t->text == S("(")) depth++;
        else if (t->kind == T_SYM && t->text == S(")")) depth--;
      }
    }
    return n;
  }
  if (n->kind == N_TYNAME && n->n == 0 && is_generic_type(n->name)) {
    Vec args = {0};
    vpush(&args, parse_type_atom(p));
    // nested generic without parentheses is not valid Lean either
    n->list = args.v;
    n->n = args.n;
  }
  Token *t = peek(p);
  if (accept_sym(p, "×")) {
    Node *pr = mk(p, N_TYPROD, t);
    pr->a = n;
    pr->b = parse_type(p);
    return pr;
  }
  if (is_sym(p, "→") || is_sym(p, "->")) {
    next(p);
    Node *fn = mk(p, N_TYFUN, t);
    fn->a = n;
    fn->b = parse_type(p);
    return fn;
  }
  return n;
}

// ------------------------------------------------------------- expressions
typedef struct {
  const char *sym;
  int prec;
  bool right;
} BinOp;
static const BinOp binops[] = {
    {"||", 30, false}, {"∨", 30, false},  {"&&", 35, false},  {"∧", 35, false},
    {"==", 50, false}, {"!=", 50, false}, {"≠", 50, false},   {"<", 50, false},
    {">", 50, false},  {"<=", 50, false}, {"≤", 50, false},   {">=", 50, false},
    {"≥", 50, false},  {"=", 50, false},  {"|||", 55, false}, {"^^^", 58, false},
    {"&&&", 60, false}, {"++", 65, false}, {"+", 65, false},  {"-", 65, false},
    {"*", 70, false},  {"/", 70, false},  {"%", 70, false},   {"<<<", 75, false},
    {">>>", 75, false}, {NULL, 0, false}};

static bool can_start_arg(P *p, Token *t) {
  switch (t->kind) {
  case T_IDENT: case T_NUM: case T_STR: case T_CHAR: case T_INTERP: return true;
  case T_DOTID: return t->space_before;
  case T_KW: return t->text == S("do") && !p->no_do;
  case T_SYM:
    if (t->text == S("(") || t->text == S("⟨") || t->text == S("#[") || t->text == S("#v[") || t->text == S("{")) return true;
    if (t->text == S("[")) return t->space_before;
    return false;
  }
  return false;
}

static Node *parse_interp(P *p, Token *t) {
  // split  text{expr}text  into parts
  Node *n = mk(p, N_INTERP, t);
  Vec parts = {0};
  const char *s = t->str;
  int len = t->slen, i = 0;
  Buf lit = {0};
  while (i <= len) {
    if (i == len || s[i] == '{') {
      if (lit.len) {
        // re-lex the literal chunk to process escapes
        Buf q = {0};
        buf_u8(&q, '"');
        buf_put(&q, lit.p, lit.len);
        buf_u8(&q, '"');
        TokenStream ts = lex(p->file, q.p, q.len, t->line, t->col);
        Node *sn = mk(p, N_STR, t);
        sn->str = ts.toks[0].str;
        sn->slen = ts.toks[0].slen;
        vpush(&parts, sn);
        lit.len = 0;
      }
      if (i == len) break;
      int depth = 1, j = i + 1;
      while (j < len && depth > 0) {
        if (s[j] == '{') depth++;
        if (s[j] == '}') depth--;
        j++;
      }
      if (depth) fatal_at(p->file, t->line, t->col, "unbalanced '{' in interpolated string");
      TokenStream ts = lex(p->file, s + i + 1, (u64)(j - i - 2), t->line, t->col);
      P sub = *p;
      sub.toks = ts.toks;
      sub.pos = 0;
      sub.pos_col = -1;
      sub.no_do = false;
      vpush(&parts, parse_expr(&sub, 0));
      if (peek(&sub)->kind != T_EOF) err(&sub, peek(&sub), "unexpected token in interpolation");
      i = j;
    } else {
      if (s[i] == '\\' && i + 1 < len) buf_u8(&lit, (u8)s[i++]);
      buf_u8(&lit, (u8)s[i++]);
    }
  }
  n->list = parts.v;
  n->n = parts.n;
  return n;
}

static Node *parse_match(P *p, bool in_do) {
  Token *t = expect_kw(p, "match");
  Node *n = mk(p, N_MATCH, t);
  Vec scr = {0};
  do {
    vpush(&scr, parse_expr(p, 0));
  } while (accept_sym(p, ","));
  expect_kw(p, "with");
  n->list = scr.v;
  n->n = scr.n;
  Vec arms = {0};
  while (is_sym(p, "|")) {
    Vec alts = {0}; // each alt is an N_ARM with only patterns filled in
    Token *arrow = NULL;
    while (accept_sym(p, "|")) {
      Node *arm = mk(p, N_ARM, peek(p));
      Vec pats = {0};
      do {
        vpush(&pats, parse_expr(p, 80));
      } while (accept_sym(p, ","));
      arm->list = pats.v;
      arm->n = pats.n;
      vpush(&alts, arm);
      if (is_sym(p, "=>")) break;
    }
    arrow = expect_sym(p, "=>");
    Node *body = in_do ? parse_block(p, arrow) : parse_expr(p, 0);
    for (int i = 0; i < alts.n; i++) {
      alts.v[i]->a = body;
      vpush(&arms, alts.v[i]);
    }
  }
  if (arms.n == 0) err(p, peek(p), "expected match alternatives");
  n->list2 = arms.v;
  n->n2 = arms.n;
  return n;
}

// let [mut] (name | pattern) [: T] (:= | ←) value      (body handled by caller)
static Node *parse_let_head(P *p) {
  Token *t = expect_kw(p, "let");
  Node *n = mk(p, N_LET, t);
  int save = p->pos_col;
  p->pos_col = t->col;
  if (accept_kw(p, "mut")) n->flag |= 1;
  int mark = lint_mark();
  if (is_sym(p, "(") || is_sym(p, "⟨")) {
    int from = p->pos;
    n->a = parse_expr(p, 80);
    for (int i = from; i < p->pos; i++) lint_bind(p, &p->toks[i], B_BODY);
  } else {
    lint_bind(p, peek(p), B_BODY);
    n->name = expect_ident(p);
  }
  if (accept_sym(p, ":")) n->type = parse_type(p);
  if (is_sym(p, "←") || is_sym(p, "<-")) {
    next(p);
    n->flag |= 2;
  } else {
    expect_sym(p, ":=");
  }
  n->b = parse_expr(p, 0);
  lint_from(mark, p->pos); // the value is not in the scope: `let x := x + 1` refers to an earlier x
  p->pos_col = save;
  return n;
}

// ---- proofs: checked by the official toolchain, erased here
static bool is_open(Token *t) { return t->kind == T_SYM && (t->text == S("(") || t->text == S("[") || t->text == S("{") || t->text == S("⟨")); }
static bool is_close(Token *t) { return t->kind == T_SYM && (t->text == S(")") || t->text == S("]") || t->text == S("}") || t->text == S("⟩")); }

// Skips a proof up to the bracket that closes what it is in, or (when it is not in brackets) to the
// first token on a later line at or left of column `col`.
static void skip_proof(P *p, int line, int col) {
  for (int depth = 0;; next(p)) {
    Token *t = peek(p);
    if (t->kind == T_EOF) return;
    if (depth == 0 && (is_close(t) || (t->kind == T_SYM && t->text == S(",")) || (t->line > line && t->col <= col))) return;
    if (is_open(t)) depth++;
    else if (is_close(t)) depth--;
  }
}

// Whether the binder type ahead, up to its `)`, is a proposition: it relates or connects values.
static bool prop_ahead(P *p) {
  for (int i = p->pos, depth = 0; p->toks[i].kind != T_EOF; i++) {
    Token *t = &p->toks[i];
    if (is_open(t)) depth++;
    else if (is_close(t) && depth-- == 0) return false;
    else if (depth == 0 && t->kind == T_SYM &&
             (t->text == S("=") || t->text == S("<") || t->text == S("≤") || t->text == S(">") || t->text == S("≥") ||
              t->text == S("≠") || t->text == S("∧") || t->text == S("∨") || t->text == S("¬") || t->text == S("↔") ||
              t->text == S("∈") || t->text == S("∣")))
      return true;
    else if (depth == 0 && t->kind == T_SYM && t->text == S(":=")) return false;
  }
  return false;
}

// `if h : c`, `for h : i in`: a name for the fact, which is a proof and erased.
// The name is a variable all the same (`lint_bind`).
static void skip_fact_name(P *p) {
  if (peek(p)->kind == T_IDENT && tok_is(peek2(p), T_SYM, ":")) lint_bind(p, next(p), B_BODY), next(p);
}

static Node *parse_primary(P *p) {
  Token *t = peek(p);
  switch (t->kind) {
  case T_NUM: {
    next(p);
    Node *n = mk(p, N_NUM, t);
    n->num = t->num;
    return n;
  }
  case T_CHAR: {
    next(p);
    Node *n = mk(p, N_CHAR, t);
    n->num = t->num;
    return n;
  }
  case T_STR: {
    next(p);
    Node *n = mk(p, N_STR, t);
    n->str = t->str;
    n->slen = t->slen;
    return n;
  }
  case T_INTERP: next(p); return parse_interp(p, t);
  case T_IDENT: {
    next(p);
    Node *n = mk(p, N_IDENT, t);
    n->name = t->text;
    return n;
  }
  case T_DOTID: {
    next(p);
    Node *n = mk(p, N_DOTID, t);
    n->name = t->text;
    return n;
  }
  case T_KW:
    if (t->text == S("by")) { // a proof, as an argument
      next(p);
      Node *n = mk(p, N_PROOF, t);
      skip_proof(p, t->line, p->pos_col >= 0 ? p->pos_col : t->col);
      return n;
    }
    if (t->text == S("have")) { // `have h : P := proof` then the term it is for
      next(p);
      skip_proof(p, t->line, t->col);
      accept_sym(p, ";");
      return parse_expr(p, 0);
    }
    if (t->text == S("if")) {
      next(p);
      Node *n = mk(p, N_IF, t);
      int mark = lint_mark();
      skip_fact_name(p);
      n->a = parse_expr(p, 0);
      expect_kw(p, "then");
      lint_from(mark, p->pos);
      n->b = parse_expr(p, 0);
      expect_kw(p, "else");
      n->c = parse_expr(p, 0);
      lint_to(mark, p->pos);
      return n;
    }
    if (t->text == S("match")) return parse_match(p, false);
    if (t->text == S("let")) {
      int mark = lint_mark();
      Node *n = parse_let_head(p);
      accept_sym(p, ";");
      n->c = parse_expr(p, 0);
      lint_to(mark, p->pos);
      return n;
    }
    if (t->text == S("do")) {
      next(p);
      return parse_block(p, t);
    }
    if (t->text == S("fun")) err(p, t, "lambdas are not supported by leanc yet");
    break;
  case T_SYM: {
    int save_col = p->pos_col;
    bool save_do = p->no_do;
    if (t->text == S("(")) {
      next(p);
      p->pos_col = -1;
      p->no_do = false;
      Node *n;
      if (accept_sym(p, ")")) {
        n = mk(p, N_UNIT, t);
      } else if (is_sym(p, "←") || is_sym(p, "<-")) {
        next(p);
        n = mk(p, N_NESTED, t);
        n->a = parse_expr(p, 0);
        expect_sym(p, ")");
      } else {
        Node *e = parse_expr(p, 0);
        if (accept_sym(p, ":")) {
          n = mk(p, N_ASCRIBE, t);
          n->a = e;
          n->type = parse_type(p);
          expect_sym(p, ")");
        } else if (is_sym(p, ",")) {
          Vec items = {0};
          vpush(&items, e);
          while (accept_sym(p, ",")) vpush(&items, parse_expr(p, 0));
          expect_sym(p, ")");
          n = mk(p, N_TUPLE, t);
          n->list = items.v;
          n->n = items.n;
        } else {
          expect_sym(p, ")");
          n = e;
        }
      }
      p->pos_col = save_col;
      p->no_do = save_do;
      return n;
    }
    if (t->text == S("⟨") || t->text == S("#[") || t->text == S("#v[")) { // #v[...]: a Vector, an array at run time
      bool anon = t->text == S("⟨");
      next(p);
      p->pos_col = -1;
      p->no_do = false;
      Vec items = {0};
      const char *close = anon ? "⟩" : "]";
      if (!is_sym(p, close)) {
        do {
          vpush(&items, parse_expr(p, 0));
        } while (accept_sym(p, ","));
      }
      expect_sym(p, close);
      Node *n = mk(p, anon ? N_ANON : N_ARRLIT, t);
      n->list = items.v;
      n->n = items.n;
      p->pos_col = save_col;
      p->no_do = save_do;
      return n;
    }
    if (t->text == S("[")) { // range  [a:b]  [:b]  [a:b:c]
      next(p);
      p->pos_col = -1;
      p->no_do = false;
      Node *n = mk(p, N_RANGE, t);
      if (!is_sym(p, ":")) n->a = parse_expr(p, 0);
      if (!is_sym(p, ":")) err(p, peek(p), "list literals are not supported; expected a range [a:b]");
      next(p);
      n->b = parse_expr(p, 0);
      if (accept_sym(p, ":")) n->c = parse_expr(p, 0);
      expect_sym(p, "]");
      p->pos_col = save_col;
      p->no_do = save_do;
      return n;
    }
    if (t->text == S("{")) {
      next(p);
      p->pos_col = -1;
      p->no_do = false;
      Node *n = mk(p, N_STRUCT, t);
      Vec fields = {0};
      if (!is_sym(p, "}")) {
        bool plain = peek(p)->kind == T_IDENT &&
                     (tok_is(peek2(p), T_SYM, ":=") || tok_is(peek2(p), T_SYM, ",") || tok_is(peek2(p), T_SYM, "}"));
        if (!plain) {
          n->a = parse_expr(p, 0);
          expect_kw(p, "with");
        }
        // Official Lean parses the fields with `sepByIndent` (Lean/Parser/Term.lean, `structInst`): the position
        // is saved where the first field starts (`withPosition`), and each field must start at a column at or
        // right of it (`checkColGe`, columns in code points as the lexer counts them).
        Token *first = peek(p);
        while (!is_sym(p, "}")) {
          Token *ft = peek(p);
          if (ft->col < first->col)
            fatal_at(p->file, ft->line, ft->col,
                     "this field starts at column %d, left of the first field's (column %d, line %d): official Lean "
                     "requires every field of a structure instance to start at or right of the first field's column",
                     ft->col, first->col, first->line);
          Node *f = mk(p, N_FIELDINIT, ft);
          f->name = expect_ident(p);
          if (accept_sym(p, ":=")) {
            f->a = parse_expr(p, 0);
          } else { // field abbreviation { x } == { x := x }
            f->a = mk(p, N_IDENT, ft);
            f->a->name = f->name;
          }
          vpush(&fields, f);
          if (!accept_sym(p, ",")) break;
        }
      }
      expect_sym(p, "}");
      n->list = fields.v;
      n->n = fields.n;
      p->pos_col = save_col;
      p->no_do = save_do;
      return n;
    }
    if (t->text == S("←") || t->text == S("<-")) { // nested action without parentheses: ⟨← a, ← b⟩, {← e}
      next(p);
      Node *n = mk(p, N_NESTED, t);
      n->a = parse_expr(p, 0);
      return n;
    }
    if (t->text == S("!") || t->text == S("¬")) {
      next(p);
      Node *n = mk(p, N_UNOP, t);
      n->name = S("!");
      n->a = parse_expr(p, 40);
      return n;
    }
    if (t->text == S("~~~")) {
      next(p);
      Node *n = mk(p, N_UNOP, t);
      n->name = t->text;
      n->a = parse_expr(p, 1000);
      return n;
    }
    if (t->text == S("-")) {
      next(p);
      Node *n = mk(p, N_UNOP, t);
      n->name = t->text;
      n->a = parse_expr(p, 75);
      return n;
    }
    break;
  }
  }
  err(p, t, "expected an expression");
  return NULL;
}

// primary followed by tight postfix operators:  .field  .1  [i]!
static Node *parse_postfix(P *p) {
  Node *n = parse_primary(p);
  for (;;) {
    Token *t = peek(p);
    if (t->space_before) break;
    if (t->kind == T_DOTID) {
      next(p);
      Node *f = mk(p, N_FIELD, t);
      f->a = n;
      f->name = t->text;
      n = f;
    } else if (t->kind == T_DOTNUM) {
      next(p);
      Node *f = mk(p, N_FIELD, t);
      f->a = n;
      f->name = fmt("%lu", t->num);
      n = f;
    } else if (tok_is(t, T_SYM, "[")) {
      next(p);
      int save = p->pos_col;
      bool save_do = p->no_do;
      p->pos_col = -1;
      p->no_do = false;
      Node *ix = mk(p, N_INDEX, t);
      ix->a = n;
      ix->b = parse_expr(p, 0);
      expect_sym(p, "]");
      p->pos_col = save;
      p->no_do = save_do;
      if (!peek(p)->space_before && is_sym(p, "!")) {
        next(p);
        ix->flag = '!';
      } else if (is_sym(p, "'")) { // a[i]'h: h proves the index in range
        next(p);
        Token *h = peek(p);
        if (is_open(h)) {
          next(p);
          skip_proof(p, h->line, -1);
          next(p);
        } else {
          next(p);
          while ((peek(p)->kind == T_DOTID || peek(p)->kind == T_DOTNUM) && !peek(p)->space_before) next(p); // h.upper, h.2
        }
        ix->flag = 'k';
      } else {
        ix->flag = 'k'; // a[i]: the official toolchain proves the index in range
        lint_auto_index = true;
      }
      n = ix;
    } else {
      break;
    }
  }
  return n;
}

static Node *parse_app(P *p) {
  Token *t = peek(p);
  Node *head = parse_postfix(p);
  Vec args = {0};
  for (;;) {
    Token *a = peek(p);
    if (!can_start_arg(p, a) || a->col <= p->pos_col) break;
    if (a->kind == T_KW) { // trailing `do` block
      vpush(&args, parse_primary(p));
      break;
    }
    vpush(&args, parse_postfix(p));
  }
  if (args.n == 0) return head;
  Node *n = mk(p, N_APP, t);
  n->a = head;
  n->list = args.v;
  n->n = args.n;
  return n;
}

static Node *parse_expr(P *p, int minprec) {
  Node *lhs = minprec >= 1000 ? parse_postfix(p) : parse_app(p);
  for (;;) {
    Token *t = peek(p);
    if (t->kind != T_SYM || t->col <= p->pos_col) break;
    if (minprec <= 0 && t->text == S("|>.")) { //  e |>.f args
      next(p);
      Token *ft = peek(p);
      Node *f = mk(p, N_FIELD, ft);
      f->a = lhs;
      f->name = expect_ident(p);
      Vec args = {0};
      while (can_start_arg(p, peek(p)) && peek(p)->col > p->pos_col && peek(p)->kind != T_KW)
        vpush(&args, parse_postfix(p));
      if (args.n) {
        Node *app = mk(p, N_APP, ft);
        app->a = f;
        app->list = args.v;
        app->n = args.n;
        lhs = app;
      } else {
        lhs = f;
      }
      continue;
    }
    if (minprec <= 10 && (t->text == S("<|") || t->text == S("$"))) { //  f <| e
      next(p);
      Node *arg = parse_expr(p, 10);
      if (lhs->kind == N_APP) {
        Vec args = {lhs->list, lhs->n, lhs->n};
        vpush(&args, arg);
        lhs->list = args.v;
        lhs->n = args.n;
      } else {
        Node *app = mk(p, N_APP, t);
        app->a = lhs;
        Vec args = {0};
        vpush(&args, arg);
        app->list = args.v;
        app->n = args.n;
        lhs = app;
      }
      continue;
    }
    const BinOp *op = NULL;
    for (int i = 0; binops[i].sym; i++)
      if (t->text == S(binops[i].sym)) op = &binops[i];
    if (!op || op->prec < minprec) break;
    next(p);
    Node *rhs = parse_expr(p, op->right ? op->prec : op->prec + 1);
    Node *n = mk(p, N_BINOP, t);
    n->name = t->text;
    n->a = lhs;
    n->b = rhs;
    lhs = n;
  }
  return lhs;
}

// --------------------------------------------------------------- do blocks
static bool block_end(P *p) {
  Token *t = peek(p);
  if (t->kind == T_EOF) return true;
  if (t->kind == T_KW)
    return t->text == S("else") || t->text == S("then") || t->text == S("with") || t->text == S("deriving") ||
           t->text == S("end");
  if (t->kind == T_SYM)
    return t->text == S(")") || t->text == S("]") || t->text == S("}") || t->text == S("⟩") || t->text == S(",") ||
           t->text == S("|");
  return false;
}

static Node *parse_block(P *p, Token *intro) {
  Token *first = peek(p);
  Node *n = mk(p, N_DO, first);
  Vec stmts = {0};
  bool save_do = p->no_do;
  p->no_do = false;
  int mark = lint_mark(); // a `let` in the block is in scope to its end
  if (first->line == intro->line) {
    vpush(&stmts, parse_stmt(p));
  } else {
    int col = first->col;
    if (col <= p->pos_col && p->pos_col >= 0 && col == 0) err(p, first, "expected an indented block");
    while (!block_end(p) && peek(p)->col == col) vpush(&stmts, parse_stmt(p));
    if (stmts.n == 0) err(p, first, "expected a statement");
  }
  lint_to(mark, p->pos);
  p->no_do = save_do;
  n->list = stmts.v;
  n->n = stmts.n;
  return n;
}

static Node *parse_cond(P *p) {
  bool save = p->no_do;
  p->no_do = true;
  Node *c = parse_expr(p, 0);
  p->no_do = save;
  return c;
}

// `col` is the column an `else` must reach to belong to this `if`; chains of
// `else if` share the column of the first `if`.
static Node *parse_do_if(P *p, int col) {
  Token *t = expect_kw(p, "if");
  Node *n = mk(p, N_IF, t);
  n->flag = 1; // statement form
  int mark = lint_mark();
  skip_fact_name(p);
  n->a = parse_expr(p, 0);
  Token *th = expect_kw(p, "then");
  lint_from(mark, p->pos); // `if h : c`: h is in scope in both branches
  n->b = parse_block(p, th);
  if (is_kw(p, "else") && peek(p)->col >= col) {
    Token *el = next(p);
    if (is_kw(p, "if") && peek(p)->line == el->line) {
      Node *blk = mk(p, N_DO, peek(p));
      blk->list = xalloc(sizeof(Node *));
      blk->list[0] = parse_do_if(p, col);
      blk->n = 1;
      n->c = blk;
    } else {
      n->c = parse_block(p, el);
    }
  }
  lint_to(mark, p->pos);
  return n;
}

static Node *parse_stmt(P *p) {
  Token *t = peek(p);
  int save = p->pos_col;
  p->pos_col = t->col;
  Node *n = NULL;
  if (t->kind == T_KW) {
    if (t->text == S("let")) {
      n = parse_let_head(p);
    } else if (t->text == S("for")) {
      next(p);
      n = mk(p, N_FOR, t);
      int mark = lint_mark(); // `for h : x in e do b`: h and x are in scope in b
      skip_fact_name(p);
      lint_bind(p, peek(p), B_BODY);
      n->name = expect_ident(p);
      expect_kw(p, "in");
      n->a = parse_cond(p);
      Token *d = expect_kw(p, "do");
      lint_from(mark, p->pos);
      n->b = parse_block(p, d);
      lint_to(mark, p->pos);
    } else if (t->text == S("while")) {
      next(p);
      n = mk(p, N_WHILE, t);
      int mark = lint_mark(); // `while h : c do b`: h is in scope in b
      skip_fact_name(p);
      n->a = parse_cond(p);
      Token *d = expect_kw(p, "do");
      lint_from(mark, p->pos);
      n->b = parse_block(p, d);
      lint_to(mark, p->pos);
    } else if (t->text == S("repeat")) {
      next(p);
      n = mk(p, N_REPEAT, t);
      n->b = parse_block(p, t);
    } else if (t->text == S("unless")) {
      next(p);
      n = mk(p, N_UNLESS, t);
      n->a = parse_cond(p);
      Token *d = expect_kw(p, "do");
      n->b = parse_block(p, d);
    } else if (t->text == S("if")) {
      n = parse_do_if(p, t->col);
    } else if (t->text == S("match")) {
      n = parse_match(p, true);
      n->flag = 1;
    } else if (t->text == S("return")) {
      next(p);
      n = mk(p, N_RETURN, t);
      Token *a = peek(p);
      if (a->line == t->line && !block_end(p)) n->a = parse_expr(p, 0);
    } else if (t->text == S("have")) { // a fact for the proofs that follow: erased
      next(p);
      skip_proof(p, t->line, t->col);
      n = mk(p, N_UNIT, t);
    } else if (t->text == S("break")) {
      next(p);
      n = mk(p, N_BREAK, t);
    } else if (t->text == S("continue")) {
      next(p);
      n = mk(p, N_CONTINUE, t);
    }
  } else if (t->kind == T_IDENT &&
             (tok_is(peek2(p), T_SYM, ":=") || tok_is(peek2(p), T_SYM, "←") || tok_is(peek2(p), T_SYM, "<-"))) {
    next(p);
    n = mk(p, N_ASSIGN, t);
    n->name = t->text;
    if (!accept_sym(p, ":=")) {
      next(p);
      n->flag |= 2;
    }
    n->a = parse_expr(p, 0);
  }
  if (!n) n = parse_expr(p, 0);
  accept_sym(p, ";");
  p->pos_col = save;
  return n;
}

// ------------------------------------------------------------ declarations
static const char *qualify(P *p, const char *name) {
  if (!p->ns[0]) return name;
  if (str_starts(name, "_root_.")) return intern(name + 7);
  return fmt("%s.%s", p->ns, name);
}

static void skip_command(P *p) {
  // skip to the next token that starts a line at column 0
  do {
    next(p);
  } while (peek(p)->kind != T_EOF && peek(p)->col != 0);
}

// Returns whether a parameter is a proof the official toolchain finds by a tactic, `(h : P := by tac)`.
static bool parse_params(P *p, Vec *out) {
  bool autoparam = false;
  while (is_sym(p, "(") || is_sym(p, "{")) {
    if (is_sym(p, "{")) { // {n : Nat}: an implicit argument, for types and proofs only; erased
      Token *t = next(p);
      for (int i = p->pos; p->toks[i].kind == T_IDENT; i++) lint_bind(p, &p->toks[i], B_PARAM);
      skip_proof(p, t->line, -1);
      expect_sym(p, "}");
      continue;
    }
    next(p);
    Vec names = {0};
    int mark = lint_mark();
    while (peek(p)->kind == T_IDENT) {
      Node *prm = mk(p, N_PARAM, peek(p));
      lint_bind(p, peek(p), B_PARAM);
      prm->name = next(p)->text;
      vpush(&names, prm);
    }
    if (names.n == 0) err(p, peek(p), "expected parameter name");
    expect_sym(p, ":");
    if (prop_ahead(p)) { // a proof: checked by the official toolchain, erased here (and so are the arguments for it)
      for (int i = mark; i < lint_mark(); i++) lint_cur->b[i].kind = B_PROOF_PARAM;
      int from = p->pos;
      skip_proof(p, peek(p)->line, -1);
      for (int i = from; i < p->pos; i++) autoparam |= tok_is(&p->toks[i], T_SYM, ":=");
      expect_sym(p, ")");
      for (int i = 0; i < names.n; i++) {
        names.v[i]->flag = 8;
        vpush(out, names.v[i]);
      }
      continue;
    }
    accept_sym(p, "@"); // borrow annotation  (x : @& T)
    if (is_sym(p, "&")) next(p);
    Node *ty = parse_type(p);
    expect_sym(p, ")");
    for (int i = 0; i < names.n; i++) {
      names.v[i]->type = ty;
      vpush(out, names.v[i]);
    }
  }
  if (is_sym(p, "{") || is_sym(p, "["))
    err(p, peek(p), "implicit and instance binders are not supported by leanc (functions must be monomorphic)");
  return autoparam;
}

static void stamp(P *p, Node *n) {
  n->ns = p->ns;
  n->opens = p->opens;
  n->nopens = p->nopens;
}

Module parse_module(const char *file, const char *src, u64 len) {
  TokenStream ts = lex(file, src, len, 1, 0);
  P P0 = {.file = file, .toks = ts.toks, .pos_col = 0, .ns = S("")};
  P *p = &P0;
  Vec decls = {0};
  Module m = {0};
  const char *ns_stack[64];
  int ns_depth = 0;
  const char *pending_extern = NULL;
  bool after_attr = false, pending_inline = false;
  bool pending_foreign = false; // @[extern] or @[implemented_by]: official Lean does not lint the parameters

  while (peek(p)->kind != T_EOF) {
    Token *t = peek(p);
    if (t->col != 0 && !after_attr) err(p, t, "expected a top-level command at column 0");
    after_attr = false;
    p->pos_col = 0;
    p->no_do = false;

    if (is_sym(p, "@")) { // attributes
      next(p);
      expect_sym(p, "[");
      while (!is_sym(p, "]")) {
        Token *a = next(p);
        if (a->kind == T_EOF) err(p, a, "unterminated attribute");
        if (a->kind == T_IDENT && a->text == S("extern") && peek(p)->kind == T_STR)
          pending_extern = intern_n(peek(p)->str, peek(p)->slen);
        if (a->kind == T_IDENT && (a->text == S("inline") || a->text == S("always_inline"))) pending_inline = true;
        if (a->kind == T_IDENT && (a->text == S("extern") || a->text == S("implemented_by"))) pending_foreign = true;
      }
      next(p);
      after_attr = true;
      continue;
    }
    if (t->kind != T_KW) {
      if (is_sym(p, "#")) { // #eval, #check, ...
        skip_command(p);
        continue;
      }
      err(p, t, "expected a declaration");
    }
    const char *kw = t->text;
    while (kw == S("private") || kw == S("protected") || kw == S("partial") || kw == S("unsafe") ||
           kw == S("noncomputable")) {
      next(p);
      Token *d = peek(p);
      if (d->kind != T_KW) err(p, d, "expected a declaration after modifier");
      t = d;
      kw = d->text;
    }
    if (kw == S("import")) {
      next(p);
      const char *name = expect_ident(p);
      const char **ni = xalloc(sizeof(char *) * (u64)(m.nimports + 1));
      memcpy(ni, m.imports, sizeof(char *) * (u64)m.nimports);
      ni[m.nimports++] = name;
      m.imports = ni;
    } else if (kw == S("namespace") || kw == S("section") || kw == S("mutual")) {
      next(p);
      if (ns_depth == 64) err(p, t, "namespaces nested too deeply");
      ns_stack[ns_depth++] = p->ns;
      if (kw == S("namespace")) {
        const char *name = expect_ident(p);
        p->ns = p->ns[0] ? fmt("%s.%s", p->ns, name) : name;
      } else if (kw == S("section") && peek(p)->kind == T_IDENT && peek(p)->col != 0) {
        next(p);
      }
    } else if (kw == S("end")) {
      next(p);
      if (peek(p)->kind == T_IDENT && peek(p)->col != 0) next(p);
      if (ns_depth == 0) err(p, t, "'end' without matching namespace/section");
      p->ns = ns_stack[--ns_depth];
    } else if (kw == S("open")) {
      next(p);
      while (peek(p)->kind == T_IDENT && peek(p)->col != 0) {
        const char **no = xalloc(sizeof(char *) * (u64)(p->nopens + 1));
        memcpy(no, p->opens, sizeof(char *) * (u64)p->nopens);
        no[p->nopens++] = next(p)->text;
        p->opens = no;
      }
      if (is_kw(p, "in")) next(p);
    } else if (kw == S("def") || kw == S("abbrev") || kw == S("opaque")) {
      next(p);
      Node *d = mk(p, N_DEF, t);
      stamp(p, d);
      d->name = qualify(p, expect_ident(p));
      LintDef *ld = xalloc(sizeof(LintDef));
      *ld = (LintDef){.file = file, .toks = p->toks, .start = (int)(t - p->toks)};
      lint_cur = ld;
      Vec params = {0};
      if (parse_params(p, &params)) {
        if (nlint_autoparam == cap_lint_autoparam) {
          cap_lint_autoparam = cap_lint_autoparam ? cap_lint_autoparam * 2 : 16;
          const char **na = xalloc(sizeof(char *) * (u64)cap_lint_autoparam);
          memcpy(na, lint_autoparam, sizeof(char *) * (u64)nlint_autoparam);
          lint_autoparam = na;
        }
        const char *dot = str_rchr(d->name, '.');
        lint_autoparam[nlint_autoparam++] = dot ? intern(dot + 1) : d->name;
      }
      d->list = params.v;
      d->n = 0;
      for (int i = 0; i < params.n; i++) // proofs are taken out; d->num marks where they were
        if (params.v[i]->flag == 8) {
          if (i < 64) d->num |= 1ull << i;
        } else d->list[d->n++] = params.v[i];
      if (accept_sym(p, ":")) d->type = parse_type(p);
      d->str = pending_extern;
      pending_extern = NULL;
      if (pending_inline) d->flag |= 4;
      pending_inline = false;
      bool is_alias = params.n == 0 && ((d->type && d->type->kind == N_TYNAME && d->type->name == S("Type")) ||
                                        (!d->type && kw == S("abbrev")));
      // `opaque x : T := v` is for Lean's kernel a constant it may not look into, which the official
      // toolchain runs as v: to leanc, which has no kernel, it is the definition x := v
      if (kw == S("opaque") && !(!d->str && is_sym(p, ":="))) {
        if (!d->str) fatal_at(file, t->line, t->col, "opaque declaration '%s' needs @[extern \"...\"] or a value", d->name);
        if (peek(p)->kind != T_EOF && peek(p)->col != 0) skip_command(p);
      } else {
        expect_sym(p, ":=");
        if (is_alias) {
          d->kind = N_ALIAS;
          d->type = parse_type(p);
        } else if (d->str) {
          // extern with a reference implementation: the body is for the
          // official toolchain; leanc substitutes its intrinsic.
          p->pos--;
          skip_command(p);
        } else {
          if (!d->type) fatal_at(file, t->line, t->col, "definition '%s' needs an explicit return type", d->name);
          ld->body = p->pos;
          lint_auto_index = false;
          d->a = parse_expr(p, 0);
          ld->end = p->pos;
          ld->auto_index = lint_auto_index;
          lint_to(0, ld->end);
          for (int i = 0; i < ld->nb; i++) // the parameters of a function with a foreign definition are not linted
            if (pending_foreign && ld->b[i].kind != B_BODY) ld->b[i].kind = -1;
          if (lint_last) lint_last->next = ld;
          else lint_defs = ld;
          lint_last = ld;
        }
      }
      lint_cur = NULL;
      pending_foreign = false;
      vpush(&decls, d);
    } else if (kw == S("structure")) {
      next(p);
      Node *d = mk(p, N_STRUCTDECL, t);
      stamp(p, d);
      d->name = qualify(p, expect_ident(p));
      if (is_kw(p, "extends")) err(p, peek(p), "'extends' is not supported");
      expect_kw(p, "where");
      Vec fields = {0};
      while (peek(p)->kind == T_IDENT && peek(p)->col != 0) {
        if (tok_is(peek2(p), T_SYM, "::")) { // custom constructor name
          next(p);
          next(p);
          continue;
        }
        Vec names = {0};
        while (peek(p)->kind == T_IDENT) {
          Node *f = mk(p, N_PARAM, peek(p));
          f->name = next(p)->text;
          vpush(&names, f);
        }
        expect_sym(p, ":");
        Node *ty = parse_type(p);
        Node *dflt = NULL;
        if (accept_sym(p, ":=")) {
          int save = p->pos_col;
          p->pos_col = names.v[0]->col;
          dflt = parse_expr(p, 0);
          p->pos_col = save;
        }
        for (int i = 0; i < names.n; i++) {
          names.v[i]->type = ty;
          names.v[i]->a = dflt;
          vpush(&fields, names.v[i]);
        }
      }
      d->list = fields.v;
      d->n = fields.n;
      if (is_kw(p, "deriving")) skip_command(p);
      vpush(&decls, d);
    } else if (kw == S("inductive")) {
      next(p);
      Node *d = mk(p, N_INDDECL, t);
      stamp(p, d);
      d->name = qualify(p, expect_ident(p));
      expect_kw(p, "where");
      Vec ctors = {0};
      while (accept_sym(p, "|")) {
        Node *c = mk(p, N_CTORDECL, peek(p));
        c->name = expect_ident(p);
        Vec params = {0};
        parse_params(p, &params);
        if (is_sym(p, ":")) err(p, peek(p), "use binder syntax for constructor fields: | ctor (x : T)");
        c->list = params.v;
        c->n = params.n;
        vpush(&ctors, c);
      }
      d->list = ctors.v;
      d->n = ctors.n;
      if (is_kw(p, "deriving")) skip_command(p);
      vpush(&decls, d);
    } else if (kw == S("theorem") || kw == S("lemma") || kw == S("instance") || kw == S("example") ||
               kw == S("set_option") || kw == S("deriving") || kw == S("attribute") || kw == S("universe") ||
               kw == S("variable") || kw == S("export") || kw == S("axiom")) {
      // Proofs and instances are checked by the official toolchain and
      // erased here: they have no run-time content in this subset.
      pending_extern = NULL;
      pending_foreign = false;
      skip_command(p);
    } else {
      err(p, t, "unsupported top-level command");
    }
  }
  m.decls = decls.v;
  m.ndecls = decls.n;
  return m;
}

// ---------------------------------------------------------- unused variables
// Official Lean's linter, with its defaults, as far as leanc's subset goes (Lean/Linter/UnusedVariables.lean):
// - a name that starts with `_` is not linted;
// - nor is a parameter of an `@[extern]` or `@[implemented_by]` function, or of an `opaque` (or `instance`,
//   `theorem`, `structure`, `inductive`: commands leanc does not parse for this);
// - a variable is used if an identifier in its scope refers to it (`x` or `x.f`; in `s!"..."`, `{x}`);
// - if the body runs a tactic (`by`, an `a[i]` without a proof, a call of a function with a proof parameter
//   `(h : P := by tac)`), variables bound in the body are not linted, nor are proof parameters (a tactic may use
//   them without naming them); data parameters still are;
// - a definition with `sorry` is not linted.
// Not covered: variables bound by `match` patterns, `fun` (which leanc does not compile), `have`, and in the
// bodies of `@[extern]` functions (which leanc skips).
static bool lint_runs_tactic(Token *t) {
  // Functions of Lean's own library with a proof parameter `(h : P := by get_elem_tactic)`, by the last part
  // of their name: Array, ByteArray, Vector.
  static const char *builtin[] = {"set", "swap", "swapAt", "back", "eraseIdx", "insertIdx", "get", "uget", "uset", NULL};
  if (t->kind == T_KW) return t->text == S("by");
  if (t->kind != T_IDENT && t->kind != T_DOTID) return false;
  const char *last = str_rchr(t->text, '.');
  last = last ? intern(last + 1) : t->text;
  for (int i = 0; builtin[i]; i++)
    if (last == S(builtin[i])) return true;
  for (int i = 0; i < nlint_autoparam; i++)
    if (last == lint_autoparam[i]) return true;
  return false;
}

static bool is_name_byte(u8 c) { return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_' || c == '\'' || c >= 0x80; }

// The binder of `d` that a reference to `name` at token k refers to: the one in scope there bound last.
static void lint_use(LintDef *d, const char *name, int k) {
  int best = -1;
  for (int j = 0; j < d->nb; j++) {
    Binder *b = &d->b[j];
    if (d->toks[b->tok].text == name && b->from <= k && k < b->to && (best < 0 || b->from >= d->b[best].from)) best = j;
  }
  if (best >= 0) d->b[best].used = true;
}

int lint_report(void) {
  int count = 0;
  for (LintDef *d = lint_defs; d; d = d->next) {
    if (d->nb == 0) continue;
    bool tactics = d->auto_index, sorry = false;
    for (int k = d->start; k < d->end; k++) {
      Token *t = &d->toks[k];
      if (t->kind == T_IDENT && (t->text == S("sorry") || t->text == S("admit"))) sorry = true;
      if (k >= d->body && lint_runs_tactic(t)) tactics = true;
    }
    if (sorry) continue;
    for (int j = 0; j < d->nb; j++)
      if (d->b[j].from < 0) d->b[j].from = d->b[j].tok + 1; // a parameter: in scope from the next token on
    for (int k = d->start; k < d->end; k++) {
      Token *t = &d->toks[k];
      if (t->kind == T_IDENT) {
        bool binds = false;
        for (int j = 0; j < d->nb; j++) binds |= d->b[j].tok == k;
        if (binds) continue;
        const char *dot = t->text;
        while (*dot && *dot != '.') dot++;
        lint_use(d, intern_n(t->text, (int)(dot - t->text)), k);
      } else if (t->kind == T_INTERP) { // the names in the {}s of s!"..."
        int depth = 0;
        for (int i = 0; i < t->slen;) {
          u8 c = (u8)t->str[i];
          if (c == '{') depth++;
          else if (c == '}') depth--;
          if (depth > 0 && is_name_byte(c) && !(c >= '0' && c <= '9') && (i == 0 || t->str[i - 1] != '.')) {
            int s = i;
            while (i < t->slen && is_name_byte((u8)t->str[i])) i++;
            lint_use(d, intern_n(t->str + s, i - s), k);
            continue;
          }
          i++;
        }
      }
    }
    // in the order they appear
    for (int last = -1;;) {
      int j = -1;
      for (int i = 0; i < d->nb; i++)
        if (d->b[i].tok > last && (j < 0 || d->b[i].tok < d->b[j].tok)) j = i;
      if (j < 0) break;
      last = d->b[j].tok;
      Binder *b = &d->b[j];
      if (b->used || b->kind < 0 || (tactics && b->kind != B_PARAM)) continue;
      Token *t = &d->toks[b->tok];
      Buf m = {0};
      buf_fmt(&m, "%s:%d:%d: warning: Variable name `%s` is not explicitly referenced. (Official Lean's unused variables "
                  "linter warns about it too; name it `_%s` if it is meant to be unused.)\n", d->file, t->line, t->col, t->text, t->text);
      plat_write(2, m.p, m.len);
      count++;
    }
  }
  return count;
}
