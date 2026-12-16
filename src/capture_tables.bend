import Base
import ./wave_single.bend as One
import ./sparse_moves.bend as S
import ./sparse_index.bend as X
import ./three_man_sparse.bend as Sparse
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
  One.generate(width, prefix)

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
    case Double{x, a, b}: pick(U32.is_eq(I.piece_code(x), I.piece_code(k)), a, b)

def score(c: Cache, +p: C.Position) -> L.WDL:
  +q = G.clocked(p, 0n)
  T.cached(100n, 0n, select(c, I.key(q)), q)

# A zeroing move always reads the clock-zero entry. Compare the decoded
# board before trusting the key, just as in T.read.
def resolve(ok: Bool, q: S.Position, v: L.WDL) -> L.WDL:
  match ok:
    case True{}: v
    case False{}: V.at_depth(100n, G.clocked(S.expand(q), 0n))

def resolved(+ok: Bool, +q: S.Position, +v: L.WDL) ->
    {resolve(ok, q, v) == T.resolve(G.clocked(S.expand(q), 0n), 100n, v, ok) : L.WDL}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def read(+q: S.Position, row: Maybe<&2, T.Entry>) -> L.WDL:
  match row:
    case None{}: V.at_depth(100n, G.clocked(S.expand(q), 0n))
    case Some{T.Row{k, v}}: resolve(X.equal(q, Sparse.position(k)), q, v)

def read_exact(+q: S.Position, +row: Maybe<&2, T.Entry>) ->
    {read(q, row) == T.read(100n, 0n, G.clocked(S.expand(q), 0n), row) : L.WDL}:
  match row:
    case None{}: {==}
    case Some{T.Row{+k, +v}}:
      +p = G.clocked(S.expand(q), 0n)
      %Sparse.decoded(k) : {read(q, row) == T.resolve(p, 100n, v, I.same_position(p, _)) : L.WDL}
      %X.equal_exact(q, Sparse.position(k)) : {read(q, row) == T.resolve(p, 100n, v, _) : L.WDL}
      resolved(X.equal(q, Sparse.position(k)), q, v)

def key_exact(+q: S.Position) -> {Sparse.key(q) == I.key(G.clocked(S.expand(q), 0n)) : U32}:
  match q:
    case S.Pos{_, _, _, _, _}: Sparse.key_exact(q)

def cached(t: T.Table, +q: S.Position) -> L.WDL:
  read(q, T.find(t, Sparse.key(q)))

def cached_exact(+t: T.Table, +q: S.Position) ->
    {cached(t, q) == T.cached(100n, 0n, t, G.clocked(S.expand(q), 0n)) : L.WDL}:
  %key_exact(q) : {cached(t, q) == T.read(100n, 0n, G.clocked(S.expand(q), 0n), T.find(t, _)) : L.WDL}
  read_exact(q, T.find(t, Sparse.key(q)))

def find_in(first: Bool, a: T.Table, b: T.Table, k: U32) -> Maybe<&2, T.Entry>:
  match first:
    case True{}: T.find(a, k)
    case False{}: T.find(b, k)

def find_in_exact(+first: Bool, +a: T.Table, +b: T.Table, +k: U32) ->
    {find_in(first, a, b, k) == T.find(pick(first, a, b), k) : Maybe<&2, T.Entry>}:
  match first:
    case True{}: {==}
    case False{}: {==}

def find(c: Cache, +k: U32) -> Maybe<&2, T.Entry>:
  match c:
    case Single{t}: T.find(t, k)
    case Double{x, a, b}: find_in(U32.is_eq(I.piece_code(x), I.piece_code(k)), a, b, k)

def found(+c: Cache, +k: U32) -> {find(c, k) == T.find(select(c, k), k) : Maybe<&2, T.Entry>}:
  match c:
    case Single{_}: {==}
    case Double{+x, +a, +b}: find_in_exact(U32.is_eq(I.piece_code(x), I.piece_code(k)), a, b, k)

def sparse(+c: Cache, +q: S.Position) -> L.WDL:
  +k = Sparse.key(q)
  read(q, find(c, k))

def sparse_exact(+c: Cache, +q: S.Position) -> {sparse(c, q) == score(c, S.expand(q)) : L.WDL}:
  %key_exact(q) : {sparse(c, q) == T.cached(100n, 0n, select(c, _), G.clocked(S.expand(q), 0n)) : L.WDL}
  +k = Sparse.key(q)
  %Equal.sym(Maybe<&2, T.Entry>, find(c, k), T.find(select(c, k), k), found(c, k)) : {read(q, _) == T.cached(100n, 0n, select(c, k), G.clocked(S.expand(q), 0n)) : L.WDL}
  cached_exact(select(c, k), q)

def Good(c: Cache) -> Data:
  match c:
    case Single{t}: T.Valid(100n, 0n, t)
    case Double{_, a, b}: Sigma<&2, &2, T.Valid(100n, 0n, a), _ => T.Valid(100n, 0n, b)>

def built(+width: Nat, +x: U32, +y: U32, +same: Bool) -> Good(build(width, x, y, same)):
  match same:
    case True{}: One.generated(width, x)
    case False{}: (One.generated(width, x), One.generated(width, y))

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
      picked(U32.is_eq(I.piece_code(x), I.piece_code(k)), a, b, l, r)

def correct(+c: Cache, +p: C.Position, good: Good(c)) -> {score(c, p) == V.value(G.clocked(p, 0n)) : L.WDL}:
  +q = G.clocked(p, 0n)
  %Equal.sym(Nat, C.clock(q), 0n, G.time(p, 0n)) : {score(c, p) == V.at_depth(Nat.sub(100n, _), q) : L.WDL}
  T.correct(100n, 0n, select(c, I.key(q)), q, selected(c, I.key(q), good))
