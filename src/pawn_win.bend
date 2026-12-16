import Base
import ./sparse_attacks.bend as Attacks
import ./capture_hint.bend as Hint
import ./four_man_index.bend as I
import ./four_man_material.bend as M
import ./table_address.bend as A
import ../laws/move_rules.bend as C
import ../laws/laws.bend as L
import ./pawn_index.bend as PI
import ./table_layout.bend as Plane
import ./sparse_moves.bend as S
import ./previous_mover.bend as Previous
import ./single_move.bend as Trial
import ./pawn_cache.bend as Cache
import ./pawn_sparse_cache.bend as Reset
import ./three_man_graph.bend as G
import ./zeroing_win.bend as Z
import ./three_man_moves_fast.bend as Fast
import ./pawn_graph.bend as D
import ./pawn_value.bend as V
import ./move_exact.bend as E
import ./kvk_move.bend as Move

# A winning pawn move settles the node at every clock below 100.
# Where the proposal predicts an immediate win, try a capture or push.
# A blocked push, a draw or any other miss keeps the full move search.
def advance(+white: Bool, a: U32, +b: U32) -> Maybe<&2, C.Move>:
  last = U32.is_eq(C.rank(b), C.choose(white, 7, 0))
  Some{C.Step{a, b, C.choose(last, 4, 0)}}

def push(on: Bool, +white: Bool, +a: U32) -> Maybe<&2, C.Move>:
  match on:
    case False{}: None{}
    case True{}: advance(white, a, C.choose(white, U32.add(a, 8), U32.sub(a, 8)))

def reply(capture: Bool, close: Bool, +w: Bool, king: U32, +a: U32, b: U32) -> Maybe<&2, C.Move>:
  match capture close:
    case True{} _: advance(w, a, b)
    case False{} True{}: Some{C.Step{king, b, 0}}
    case False{} False{}: push(True{}, w, a)

def opposed(+w: Bool, +king: U32, +a: U32, +b: U32) -> Maybe<&2, C.Move>:
  reply(Attacks.attack([], w, C.Pawn{}, a, b), Attacks.attack([], w, C.King{}, king, b), w, king, a, b)

def pawns(together: Bool, ours: Bool, +w: Bool, raw: U32, a: U32, b: U32) -> Maybe<&2, C.Move>:
  match together ours:
    case True{} _: push(ours, w, C.choose(w, b, a))
    case False{} True{}: opposed(w, Hint.king(w, raw), a, b)
    case False{} False{}: opposed(w, Hint.king(w, raw), b, a)

def companion(together: Bool, ours: Bool, +w: Bool, +raw: U32, a: U32, piece: M.Piece) -> Maybe<&2, C.Move>:
  match together ours:
    case True{} _: push(ours, w, a)
    case False{} True{}: opposed(w, Hint.king(w, raw), a, I.square(raw, 13n))
    case False{} False{}: Hint.major(w, Hint.king(w, raw), I.square(raw, 13n), a, piece)

def choose(s: PI.Layout, +w: Bool, raw: U32) -> Maybe<&2, C.Move>:
  match s:
    case PI.Solo{v, a}: push(Bool.not(Bool.xor(w, v)), w, a)
    case PI.WithPawn{+v, a, c, b}: pawns(Bool.not(Bool.xor(v, c)), Bool.not(Bool.xor(w, v)), w, raw, a, b)
    case PI.WithPiece{+v, a, c, x}: companion(Bool.not(Bool.xor(v, c)), Bool.not(Bool.xor(w, v)), w, raw, a, x)

def plan(+s: Plane.Layout, fast: Bool, k: A.Key) -> Maybe<&2, C.Move>:
  match s fast:
    case Plane.Layout{_, Plane.FixedPawns{l}} True{}:
      +raw = A.low(Plane.board_key(s, k))
      choose(l, U32.is_ne(U32.and(raw, 1), 0), raw)
    case Plane.Layout{_, Plane.FixedPawns{_}} False{}: None{}
    case Plane.Layout{_, Plane.Grouped{_, _}} _: None{}

def quick(c: Cache.Stock, xs: S.Rows) -> Bool:
  match xs:
    case S.Played{_, q, True{}} <> _: Z.loss(Reset.trial(c, q))
    case _: False{}

def test(c: Cache.Stock, p: S.Position, candidate: Maybe<&2, C.Move>) -> Bool:
  match candidate:
    case None{}: False{}
    case Some{m}: quick(c, Trial.play(p, m))

# Its specification selects the same move from all legal continuations.
def decisive(c: Cache.Stock, xs: E.Rows) -> Bool:
  match xs:
    case C.Played{_, q, True{}} <> _: Z.loss(Cache.reset(c, q))
    case _: False{}

def found(c: Cache.Stock, p: C.Position, candidate: Maybe<&2, C.Move>) -> Bool:
  match candidate:
    case None{}: False{}
    case Some{m}: decisive(c, L.for_move(m, Fast.all_moves(p)))

def decisive_exact(+c: Cache.Stock, +xs: S.Rows, safe: Previous.All(xs), good: Cache.Sound(c)) ->
    {quick(c, xs) == decisive(c, S.dense(xs)) : Bool}:
  match xs:
    case Nil{}: {==}
    case S.Played{_, _, False{}} <> _: {==}
    case S.Played{_, +q, True{}} <> _:
      (ok, _) = safe
      +p = S.position(q)
      Equal.cong(L.WDL, Bool, Z.loss, Reset.trial(c, q), Cache.reset(c, S.expand(p)), Reset.trial_exact(c, q, ok, good))

def tested(+c: Cache.Stock, +p: S.Position, +candidate: Maybe<&2, C.Move>, good: Cache.Sound(c)) ->
    {test(c, p, candidate) == found(c, S.expand(p), candidate) : Bool}:
  match candidate:
    case None{}: {==}
    case Some{+m}:
      +q = S.expand(p)
      %Equal.sym(E.Rows, L.for_move(m, Fast.all_moves(q)), C.reference(q, m), Trial.included(q, m)) :
        {test(c, p, candidate) == decisive(c, _) : Bool}
      %Trial.exact(p, m) : {test(c, p, candidate) == decisive(c, _) : Bool}
      decisive_exact(c, Trial.play(p, m), Trial.legal(p, m), good)

def hit(+c: Cache.Stock, +xs: E.Rows, good: Cache.Sound(c),
        yes: {decisive(c, xs) == True{} : Bool}) -> Z.Hit(~D.fallback, 0n, xs):
  match xs:
    case Nil{}: Move.absurd_bool(yes)
    case C.Played{_, _, False{}} <> _: Move.absurd_bool(yes)
    case C.Played{_, +p, True{}} <> _:
      %Cache.reset_correct(c, p, good) : {_ == L.Loss{} : L.WDL}
      Z.lost(Cache.reset(c, p), yes)

def Goal(+xs: E.Rows, +h: Nat) -> Data: Z.Goal(~D.fallback, 0n, xs, h)

def score(+c: Cache.Stock, +p: C.Position, +candidate: Maybe<&2, C.Move>, +h: Nat,
          good: Cache.Sound(c), yes: {found(c, p, candidate) == True{} : Bool}) -> Goal(Fast.all_moves(p), h):
  match candidate:
    case None{}: Empty.absurd(Goal(Fast.all_moves(p), h), Move.absurd_bool(yes))
    case Some{+m}:
      +xs = Fast.all_moves(p)
      Z.witness(~D.fallback, 0n, m, xs, h, hit(c, L.for_move(m, xs), good, yes))

def live(+xs: E.Rows, +h: Nat, ok: Goal(xs, h)) -> {L.no_moves(xs) == False{} : Bool}:
  (yes, _) = ok
  yes

def folded(+xs: E.Rows, +v: L.WDL) -> {D.best(xs, v) == Z.fold(~D.fallback, 0n, xs, v) : L.WDL}:
  match xs:
    case Nil{}: {==}
    case +r <> +t: folded(t, L.better(v, L.flip(V.value(L.child(r)))))

def best(+xs: E.Rows, +h: Nat, ok: Goal(xs, h)) -> {D.best(G.rows(h, xs), L.Loss{}) == L.Win{} : L.WDL}:
  (_, yes) = ok
  +rows = G.rows(h, xs)
  Equal.trans(L.WDL, D.best(rows, L.Loss{}), Z.fold(~D.fallback, 0n, rows, L.Loss{}), L.Win{}, folded(rows, L.Loss{}), yes)
