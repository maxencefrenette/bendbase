import Base
import ../laws/move_rules.bend as C
import ../laws/laws.bend as L
import ./capture_hint.bend as Hint
import ./capture_tables.bend as Lower
import ./four_man_index.bend as I
import ./four_man_material.bend as M
import ./table_address.bend as A
import ./four_man_graph.bend as D
import ./four_man_sparse_edges.bend as Edges
import ./four_man_value.bend as F
import ./sparse_moves.bend as S
import ./single_move.bend as Trial
import ./zeroing_win.bend as Z
import ./material_weight.bend as W
import ./three_man_graph.bend as G
import ./three_man_value.bend as V
import ./three_man_moves_fast.bend as Fast
import ./move_exact.bend as E
import ./king_safety.bend as K
import ./kvk_move.bend as Move

# Try taking the enemy officer first if we retain a queen or rook.
def capture(ours: Bool, +w: Bool, +raw: U32, x: M.Piece, y: M.Piece) -> Maybe<&2, C.Move>:
  match ours:
    case True{}: Hint.major(w, Hint.king(w, raw), I.square(raw, 13n), I.square(raw, 19n), x)
    case False{}: Hint.major(w, Hint.king(w, raw), I.square(raw, 19n), I.square(raw, 13n), y)

def plan(fast: Bool, +s: D.Layout, k: A.Key) -> Maybe<&2, C.Move>:
  match fast s:
    case False{} _: None{}
    case True{} D.Layout{M.Together{_, _}, _, _}: None{}
    case True{} D.Layout{M.Apart{x, y}, +owner, _}:
      +raw = D.raw(s, k)
      +w = U32.is_ne(U32.and(raw, 1), 0)
      capture(Bool.not(Bool.xor(owner, w)), w, raw, x, y)

def quick(c: Lower.Cache, xs: S.Rows) -> Bool:
  match xs:
    case S.Played{_, q, True{}} <> _:
      +p = S.position(q)
      W.single(Edges.weight(p)) && Z.loss(Lower.sparse(c, p))
    case _: False{}

def test(c: Lower.Cache, p: S.Position, candidate: Maybe<&2, C.Move>) -> Bool:
  match candidate:
    case None{}: False{}
    case Some{m}: quick(c, Trial.play(p, m))

def decisive(c: Lower.Cache, xs: E.Rows) -> Bool:
  match xs:
    case C.Played{_, +p, True{}} <> _:
      W.single(W.pieces(G.clocked(p, 0n))) && Z.loss(Lower.score(c, p))
    case _: False{}

def found(c: Lower.Cache, p: C.Position, candidate: Maybe<&2, C.Move>) -> Bool:
  match candidate:
    case None{}: False{}
    case Some{m}: decisive(c, L.for_move(m, Fast.all_moves(p)))

def decisive_exact(+c: Lower.Cache, +xs: S.Rows) -> {quick(c, xs) == decisive(c, S.dense(xs)) : Bool}:
  match xs:
    case Nil{}: {==}
    case S.Played{_, _, False{}} <> _: {==}
    case S.Played{_, +q, True{}} <> _:
      +p = S.position(q)
      %Edges.weight_exact(p) : {quick(c, xs) == W.single(_) && Z.loss(Lower.score(c, S.expand(p))) : Bool}
      %Lower.sparse_exact(c, p) : {quick(c, xs) == W.single(Edges.weight(p)) && Z.loss(_) : Bool}
      {==}

def tested(+c: Lower.Cache, +p: S.Position, +candidate: Maybe<&2, C.Move>) ->
    {test(c, p, candidate) == found(c, S.expand(p), candidate) : Bool}:
  match candidate:
    case None{}: {==}
    case Some{+m}:
      +q = S.expand(p)
      %Equal.sym(E.Rows, L.for_move(m, Fast.all_moves(q)), C.reference(q, m), Trial.included(q, m)) :
        {test(c, p, candidate) == decisive(c, _) : Bool}
      %Trial.exact(p, m) : {test(c, p, candidate) == decisive(c, _) : Bool}
      decisive_exact(c, Trial.play(p, m))

def hit(+c: Lower.Cache, +xs: E.Rows, +f: Nat, good: Lower.Good(c),
        +yes: {decisive(c, xs) == True{} : Bool}) -> Z.Hit(~F.layer, f, xs):
  match xs:
    case Nil{}: Move.absurd_bool(yes)
    case C.Played{_, _, False{}} <> _: Move.absurd_bool(yes)
    case C.Played{_, +p, True{}} <> _:
      +q = G.clocked(p, 0n)
      +small = W.single(W.pieces(q))
      +loss = Z.loss(Lower.score(c, p))
      %Equal.sym(L.WDL, F.layer(f, q), Lower.score(c, p),
          Equal.trans(L.WDL, F.layer(f, q), V.value(q), Lower.score(c, p),
            F.small_score(f, q, K.and_left(small, loss, yes)), Equal.sym(L.WDL, Lower.score(c, p), V.value(q), Lower.correct(c, p, good)))) :
        {_ == L.Loss{} : L.WDL}
      Z.lost(Lower.score(c, p), K.and_right(small, loss, yes))

def score(+c: Lower.Cache, +p: C.Position, +candidate: Maybe<&2, C.Move>, +f: Nat, +h: Nat,
          good: Lower.Good(c), yes: {found(c, p, candidate) == True{} : Bool}) -> Z.Goal(~F.layer, f, Fast.all_moves(p), h):
  match candidate:
    case None{}: Empty.absurd(Z.Goal(~F.layer, f, Fast.all_moves(p), h), Move.absurd_bool(yes))
    case Some{+m}:
      +xs = Fast.all_moves(p)
      Z.witness(~F.layer, f, m, xs, h, hit(c, L.for_move(m, xs), f, good, yes))

def folded(+f: Nat, +xs: E.Rows, +v: L.WDL) -> {F.fold(f, xs, v) == Z.fold(~F.layer, f, xs, v) : L.WDL}:
  match xs:
    case Nil{}: F.fold_empty(f, v)
    case +r <> +t:
      +next = L.better(v, L.flip(F.layer(f, L.child(r))))
      Equal.trans(L.WDL, F.fold(f, xs, v), F.fold(f, t, next), Z.fold(~F.layer, f, t, next),
        F.fold_step(f, r, t, v), folded(f, t, next))

def live(+f: Nat, +xs: E.Rows, +h: Nat, ok: Z.Goal(~F.layer, f, xs, h)) -> {L.no_moves(xs) == False{} : Bool}:
  (yes, _) = ok
  yes

def best(+f: Nat, +xs: E.Rows, +h: Nat, ok: Z.Goal(~F.layer, f, xs, h)) -> {F.fold(f, G.rows(h, xs), L.Loss{}) == L.Win{} : L.WDL}:
  (_, yes) = ok
  +rows = G.rows(h, xs)
  Equal.trans(L.WDL, F.fold(f, rows, L.Loss{}), Z.fold(~F.layer, f, rows, L.Loss{}), L.Win{}, folded(f, rows, L.Loss{}), yes)
