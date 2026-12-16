import Base
import ./mapped_placement.bend as Placed
import ./sparse_safety.bend as Safe
import ../laws/move_rules.bend as C
import ../laws/laws.bend as L
import ./table_address.bend as A
import ./table_layout.bend as I
import ./pawn_sparse_index.bend as Z
import ./pawn_index.bend as P
import ./pawn_cache.bend as Cache
import ./pawn_value.bend as V
import ./four_man_material.bend as Officer
import ./four_man_index.bend as Index
import ./four_man_graph.bend as D
import ./material_weight.bend as W
import ./board_symmetry.bend as S
import ./mapped_board.bend as B
import ./symmetric_moves.bend as M
import ./symmetric_value.bend as Value
import ./four_man_symmetry.bend as Four
import ./king_safety.bend as K
import ./kvk_move.bend as Move

# Compare the two decoded boards. Pawns on the same side may appear in
# a different order in the reflected layout.
def pawn(w: Bool) -> C.Cell: C.Man{w, C.Pawn{}}
def officer(w: Bool, k: Officer.Piece) -> C.Cell: C.Man{w, Officer.kind(k)}

def extras(+f: U32, +r: Bool, s: P.Layout, t: P.Layout, k: U32, j: U32) -> Bool:
  match s t:
    case P.Solo{w, a} P.Solo{v, b}: Placed.aligned(f, r, a, b, pawn(w), pawn(v))
    case P.WithPiece{w, a, m, x} P.WithPiece{v, b, n, y}:
      Placed.two(f, r, a, Index.square(k, 13n), b, Index.square(j, 13n), pawn(w), officer(m, x), pawn(v), officer(n, y))
    case P.WithPawn{w, +a, m, x} P.WithPawn{v, +b, n, y}:
      Placed.compare(U32.is_ne(S.square(f, a), b), f, r, a, x, b, y, pawn(w), pawn(m), pawn(v), pawn(n))
    case _ _: False{}

def board(+s: P.Layout, +k: U32) -> C.Board: P.extras(s, P.kings(k), k)

def unmatched(+f: U32, +r: Bool, +s: P.Layout, +t: P.Layout, +k: U32, +j: U32, bad: {False{} == True{} : Bool}) ->
    B.Match(f, r, board(s, k), board(t, j)):
  Empty.absurd(B.Match(f, r, board(s, k), board(t, j)), Move.absurd_bool(bad))

def added(+f: U32, +g: U32, +r: Bool, +s: P.Layout, +t: P.Layout, +k: U32, +j: U32,
          ok: S.Good(f, g), base: B.Match(f, r, P.kings(k), P.kings(j)), yes: {extras(f, r, s, t, k, j) == True{} : Bool}) ->
    B.Match(f, r, board(s, k), board(t, j)):
  match s t:
    case P.Solo{+w, +a} P.Solo{+v, +b}: Placed.put(f, g, r, P.kings(k), P.kings(j), a, b, pawn(w), pawn(v), ok, base, yes)
    case P.WithPiece{+w, +a, +m, +x} P.WithPiece{+v, +b, +n, +y}:
      Placed.placed(f, g, r, P.kings(k), P.kings(j), a, Index.square(k, 13n), b, Index.square(j, 13n), pawn(w), officer(m, x), pawn(v), officer(n, y), ok, base, yes)
    case P.WithPawn{+w, +a, +m, +x} P.WithPawn{+v, +b, +n, +y}:
      Placed.compared(U32.is_ne(S.square(f, a), b), f, g, r, P.kings(k), P.kings(j), a, x, b, y, pawn(w), pawn(m), pawn(v), pawn(n), ok, base, yes)
    case P.Solo{_, _} P.WithPiece{_, _, _, _}: unmatched(f, r, s, t, k, j, yes)
    case P.Solo{_, _} P.WithPawn{_, _, _, _}: unmatched(f, r, s, t, k, j, yes)
    case P.WithPiece{_, _, _, _} P.Solo{_, _}: unmatched(f, r, s, t, k, j, yes)
    case P.WithPiece{_, _, _, _} P.WithPawn{_, _, _, _}: unmatched(f, r, s, t, k, j, yes)
    case P.WithPawn{_, _, _, _} P.Solo{_, _}: unmatched(f, r, s, t, k, j, yes)
    case P.WithPawn{_, _, _, _} P.WithPiece{_, _, _, _}: unmatched(f, r, s, t, k, j, yes)

def pieces(+f: U32, +r: Bool, +s: P.Layout, +t: P.Layout, +k: U32, +j: U32) -> Bool:
  Four.kings_ok(f, r, k, j) && extras(f, r, s, t, k, j)

def matched(+f: U32, +g: U32, +r: Bool, +s: P.Layout, +t: P.Layout, +k: U32, +j: U32,
            +ok: S.Good(f, g), +yes: {pieces(f, r, s, t, k, j) == True{} : Bool}) ->
    B.Match(f, r, board(s, k), board(t, j)):
  +kings = Four.kings_ok(f, r, k, j)
  +placed = extras(f, r, s, t, k, j)
  base = Placed.compared(r, f, g, r, Placed.blank(), Placed.blank(), Index.square(k, 1n), Index.square(k, 7n), Index.square(j, 1n), Index.square(j, 7n),
    Placed.king(True{}), Placed.king(False{}), Placed.king(True{}), Placed.king(False{}), ok, Placed.empty(f, r), K.and_left(kings, placed, yes))
  added(f, g, r, s, t, k, j, ok, base, K.and_right(kings, placed, yes))

def mobile(c: Bool, s: P.Layout, a: A.Key) -> U32: A.low(I.board_key(Z.layout(c, s), a))

def flags(+r: Bool, +c: Bool, +s: P.Layout, +t: P.Layout, +a: A.Key) -> Bool:
  +l = Z.layout(c, s)
  +u = Z.layout(c, t)
  +k = mobile(c, s, a)
  +j = mobile(c, t, a)
  (U32.is_eq(I.rights(l, a), 0) && U32.is_eq(I.rights(u, a), 0)) &&
    (S.same(B.color(r, Four.turn(k)), Four.turn(j)) && S.same(P.distinct(s, k), P.distinct(t, j)))

def eligible(+f: U32, +r: Bool, +c: Bool, +s: P.Layout, +t: P.Layout, +a: A.Key) -> Bool:
  flags(r, c, s, t, a) && pieces(f, r, s, t, mobile(c, s, a), mobile(c, t, a))

def evaluate(+on: Bool, +b: C.Board, +w: Bool, +h: Nat, +e: U32) -> L.WDL:
  D.stored(D.gate(on && True{}, u => ((on && True{}) && Bool.not(V.legacy(W.board(b)))) && Safe.safe(b, Bool.not(w))),
    u => V.value(M.position(b, w, h, e)))

def no_flags(+s: P.Layout, +k: U32) -> {I.flags(I.FixedPawns{s}, 0, k) == True{} : Bool}:
  match s:
    case P.Solo{_, _}: {==}
    case P.WithPiece{_, _, _, _}: {==}
    case P.WithPawn{_, _, _, _}: {==}

def ordinary(+c: Bool, +s: P.Layout, +a: A.Key, +h: Nat, +e: U32, no: {I.rights(Z.layout(c, s), a) == 0 : U32}) ->
    {Cache.slot(Z.layout(c, s), e, h, a) ==
      evaluate(P.distinct(s, mobile(c, s, a)), board(s, mobile(c, s, a)), Four.turn(mobile(c, s, a)), h, e) : L.WDL}:
  +l = Z.layout(c, s)
  +k = mobile(c, s, a)
  +b = board(s, k)
  +w = Four.turn(k)
  +on = P.distinct(s, k)
  %Equal.sym(U32, I.rights(l, a), 0, no) :
    {D.stored(D.gate(on && I.flags(I.FixedPawns{s}, _, k), u => I.allowed(l, a, C.Pos{b, w, _, 64, 0n})),
      u => V.value(C.Pos{b, w, _, e, h})) == evaluate(on, b, w, h, e) : L.WDL}
  %Equal.sym(Bool, I.flags(I.FixedPawns{s}, 0, k), True{}, no_flags(s, k)) :
    {D.stored(D.gate(on && _, u => I.allowed(l, a, C.Pos{b, w, 0, 64, 0n})),
      u => V.value(C.Pos{b, w, 0, e, h})) == evaluate(on, b, w, h, e) : L.WDL}
  {==}

def scores(+f: U32, +g: U32, +r: Bool, +b: C.Board, +d: C.Board, +w: Bool, +v: Bool, +h: Nat, +e: U32, +x: Bool, +y: Bool,
           +ok: S.Good(f, g), +boards: B.Match(f, r, b, d), turn: {B.color(r, w) == v : Bool}, on: {x == y : Bool}) ->
    {evaluate(x, b, w, h, e) == evaluate(y, d, v, h, S.ep(f, e)) : L.WDL}:
  +a = evaluate(x, b, w, h, e)
  +u = B.color(r, w)
  +gate = D.gate(x && True{}, z => ((x && True{}) && Bool.not(V.legacy(W.board(b)))) && Safe.safe(b, Bool.not(w)))
  %on : {a == evaluate(_, d, v, h, S.ep(f, e)) : L.WDL}
  %turn : {a == evaluate(x, d, _, h, S.ep(f, e)) : L.WDL}
  %B.weight(f, r, b, d, boards) :
    {a == D.stored(D.gate(x && True{}, z => ((x && True{}) && Bool.not(V.legacy(_))) && Safe.safe(d, Bool.not(u))), z => V.value(M.position(d, u, h, S.ep(f, e)))) : L.WDL}
  %Four.previous_safe(f, g, r, b, d, w, ok, boards) :
    {a == D.stored(D.gate(x && True{}, z => ((x && True{}) && Bool.not(V.legacy(W.board(b)))) && _), z => V.value(M.position(d, u, h, S.ep(f, e)))) : L.WDL}
  Four.stored(gate, V.value(M.position(b, w, h, e)), V.value(M.position(d, u, h, S.ep(f, e))), Value.pawns(f, g, r, b, d, w, h, e, ok, boards))

def equal(+f: U32, +g: U32, +r: Bool, +c: Bool, +s: P.Layout, +t: P.Layout, +a: A.Key, +h: Nat, +e: U32,
          +ok: S.Good(f, g), +eq: {eligible(f, r, c, s, t, a) == True{} : Bool}) ->
    {Cache.slot(Z.layout(c, s), e, h, a) == Cache.slot(Z.layout(c, t), S.ep(f, e), h, a) : L.WDL}:
  +l = Z.layout(c, s)
  +u = Z.layout(c, t)
  +k = mobile(c, s, a)
  +j = mobile(c, t, a)
  +x = P.distinct(s, k)
  +y = P.distinct(t, j)
  +a0 = U32.is_eq(I.rights(l, a), 0)
  +b0 = U32.is_eq(I.rights(u, a), 0)
  +turn = S.same(B.color(r, Four.turn(k)), Four.turn(j))
  +group = S.same(x, y)
  +test = flags(r, c, s, t, a)
  +both = pieces(f, r, s, t, k, j)
  +valid = K.and_left(test, both, eq)
  +rights = K.and_left(a0 && b0, turn && group, valid)
  +sides = K.and_right(a0 && b0, turn && group, valid)
  +a_zero = Move.eq_u32(I.rights(l, a), 0, K.and_left(a0, b0, rights))
  +b_zero = Move.eq_u32(I.rights(u, a), 0, K.and_right(a0, b0, rights))
  %Equal.sym(L.WDL, Cache.slot(l, e, h, a), evaluate(x, board(s, k), Four.turn(k), h, e), ordinary(c, s, a, h, e, a_zero)) :
    {_ == Cache.slot(u, S.ep(f, e), h, a) : L.WDL}
  %Equal.sym(L.WDL, Cache.slot(u, S.ep(f, e), h, a), evaluate(y, board(t, j), Four.turn(j), h, S.ep(f, e)), ordinary(c, t, a, h, S.ep(f, e), b_zero)) :
    {evaluate(x, board(s, k), Four.turn(k), h, e) == _ : L.WDL}
  scores(f, g, r, board(s, k), board(t, j), Four.turn(k), Four.turn(j), h, e, x, y, ok,
    matched(f, g, r, s, t, k, j, ok, K.and_right(test, both, eq)),
    S.agree(B.color(r, Four.turn(k)), Four.turn(j), K.and_left(turn, group, sides)), S.agree(x, y, K.and_right(turn, group, sides)))
