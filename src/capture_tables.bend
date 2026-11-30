import Base
import ../laws/move_rules.bend as C
import ../laws/laws.bend as L
import ./four_man_material.bend as M
import ./three_man_index.bend as I
import ./three_man_layers.bend as T
import ./three_man_value.bend as V
import ./three_man_graph.bend as G

type Cache is Data:
  Single{table: T.Table}
  Double{prefix: U32, first: T.Table, second: T.Table}

def table(+width: Nat, +prefix: U32) -> T.Table:
  T.generate(width, 100n, 0n, prefix)

def build(+width: Nat, +first: U32, +second: U32, same: Bool) -> Cache:
  match same:
    case True{}: Single{table(width, first)}
    case False{}:
      a b = table(width, first) table(width, second)
      Double{first, a, b}

def for_pieces(+width: Nat, +a: M.Piece, +b: M.Piece) -> Cache:
  +x = I.kind_prefix(M.kind(a))
  +y = I.kind_prefix(M.kind(b))
  build(width, x, y, U32.is_eq(x, y))

def generate(+width: Nat, pair: M.Pairing) -> Cache:
  match pair:
    case M.Together{a, b}: for_pieces(width, a, b)
    case M.Apart{a, b}: for_pieces(width, a, b)

def pick(first: Bool, a: T.Table, b: T.Table) -> T.Table:
  match first:
    case True{}: a
    case False{}: b

def select(cache: Cache, k: U32) -> T.Table:
  match cache:
    case Single{t}: t
    case Double{x, a, b}: pick(U32.is_eq(U32.shrn(x, 20n), U32.shrn(k, 20n)), a, b)

def score(c: Cache, +p: C.Position) -> L.WDL:
  +q = G.clocked(p, 0n)
  T.cached(100n, 0n, select(c, I.key(q)), q)

def Good(c: Cache) -> Data:
  match c:
    case Single{t}: T.Valid(100n, 0n, t)
    case Double{_, a, b}: Sigma<&2, &2, T.Valid(100n, 0n, a), _ => T.Valid(100n, 0n, b)>

def built(+width: Nat, +x: U32, +y: U32, +same: Bool) -> Good(build(width, x, y, same)):
  match same:
    case True{}: T.generated(width, 100n, 0n, x)
    case False{}: (T.generated(width, 100n, 0n, x), T.generated(width, 100n, 0n, y))

def generated(+width: Nat, +pair: M.Pairing) -> Good(generate(width, pair)):
  match pair:
    case M.Together{+a, +b}: built(width, I.kind_prefix(M.kind(a)), I.kind_prefix(M.kind(b)), U32.is_eq(I.kind_prefix(M.kind(a)), I.kind_prefix(M.kind(b))))
    case M.Apart{+a, +b}: built(width, I.kind_prefix(M.kind(a)), I.kind_prefix(M.kind(b)), U32.is_eq(I.kind_prefix(M.kind(a)), I.kind_prefix(M.kind(b))))

def picked(+first: Bool, +a: T.Table, +b: T.Table, l: T.Valid(100n, 0n, a), r: T.Valid(100n, 0n, b)) -> T.Valid(100n, 0n, pick(first, a, b)):
  match first:
    case True{}: l
    case False{}: r

def selected(+c: Cache, +k: U32, good: Good(c)) -> T.Valid(100n, 0n, select(c, k)):
  match c:
    case Single{t}: good
    case Double{+x, +a, +b}:
      (l, r) = good
      picked(U32.is_eq(U32.shrn(x, 20n), U32.shrn(k, 20n)), a, b, l, r)

def correct(+c: Cache, +p: C.Position, good: Good(c)) -> {score(c, p) == V.value(G.clocked(p, 0n)) : L.WDL}:
  +q = G.clocked(p, 0n)
  %Equal.sym(Nat, C.clock(q), 0n, G.time(p, 0n)) : {score(c, p) == V.at_depth(Nat.sub(100n, _), q) : L.WDL}
  T.correct(100n, 0n, select(c, I.key(q)), q, selected(c, I.key(q), good))
