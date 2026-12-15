import Base
import ./fixed_target.bend as Check
import ./previous_mover.bend as PreviousMover
import ./material_weight.bend as W
import ./sparse_index.bend as X
import ../laws/move_rules.bend as C
import ./sparse_moves.bend as P
import ./sparse_board.bend as B
import ./fixed_board.bend as Fixed
import ./four_man_sparse_index.bend as Sparse
import ./four_man_graph.bend as Four
import ./four_man_index.bend as F
import ./four_man_material.bend as M
import ./three_man_index.bend as I
import ./pawn_index.bend as Pawns
import ./pawn_value.bend as V
import ./table_address.bend as A
import ./table_layout.bend as Plane
import ./castling.bend as Castle

def board(s: Pawns.Layout, +k: U32) -> Fixed.Four:
  match s:
    case Pawns.Solo{w, a}: Fixed.fill(F.square(k, 1n), F.square(k, 7n), a, w, C.Pawn{})
    case Pawns.WithPiece{w, a, v, x}: Fixed.slots(F.square(k, 1n), F.square(k, 7n), a, w, C.Pawn{}, F.square(k, 13n), v, M.kind(x))
    case Pawns.WithPawn{w, a, v, b}: Fixed.slots(F.square(k, 1n), F.square(k, 7n), a, w, C.Pawn{}, b, v, C.Pawn{})

def board_exact(+s: Pawns.Layout, +k: U32) -> {B.expand(Fixed.as4(board(s, k))) == Pawns.extras(s, Pawns.kings(k), k) : C.Board}:
  match s:
    case Pawns.Solo{+w, +a}: Fixed.fill_exact(F.square(k, 1n), F.square(k, 7n), a, w, C.Pawn{})
    case Pawns.WithPiece{+w, +a, +v, +x}: Fixed.four_exact(F.square(k, 1n), F.square(k, 7n), a, w, C.Pawn{}, F.square(k, 13n), v, M.kind(x))
    case Pawns.WithPawn{+w, +a, +v, +b}: Fixed.four_exact(F.square(k, 1n), F.square(k, 7n), a, w, C.Pawn{}, b, v, C.Pawn{})

def layout(castle: Bool, s: Pawns.Layout) -> Plane.Layout: Plane.Layout{castle, Plane.FixedPawns{s}}

def target(+castle: Bool, +s: Pawns.Layout, +k: A.Key, ep: U32) -> Fixed.Target:
  +l = layout(castle, s)
  +b = A.low(Plane.board_key(l, k))
  Fixed.Target{board(s, b), I.bit(b, 1), Plane.rights(l, k), ep}

def position(castle: Bool, s: Pawns.Layout, k: A.Key, ep: U32) -> P.Position:
  P.sparse(target(castle, s, k, ep))

def decoded(+castle: Bool, +s: Pawns.Layout, +k: A.Key, +ep: U32) ->
    {P.expand(position(castle, s, k, ep)) == Plane.position(layout(castle, s), k, ep, 0n) : C.Position}:
  +l = layout(castle, s)
  +b = A.low(Plane.board_key(l, k))
  +r = Plane.rights(l, k)
  %board_exact(s, b) : {P.expand(position(castle, s, k, ep)) == C.Pos{_, I.bit(b, 1), r, ep, 0n} : C.Position}
  {==}

def mobile(+p: P.Position) -> U32:
  match p:
    case P.Pos{b, w, _, _, _}: U32.or(U32.shl(U32.and(X.squares(b, 0), 262143)), C.choose(w, 1, 0))

def mobile_exact(+p: P.Position) -> {mobile(p) == Pawns.mobile(P.expand(p)) : U32}:
  match p:
    case P.Pos{+b, +w, _, _, _}: Equal.cong(U32, U32, v => U32.or(U32.shl(U32.and(v, 262143)), C.choose(w, 1, 0)), X.squares(b, 0), I.squares(B.expand(b), 0), X.squares_exact(b, 0))

def rights(p: P.Position) -> U32:
  match p:
    case P.Pos{_, _, r, _, _}: r

def rights_exact(+p: P.Position) -> {rights(p) == Castle.rights(P.expand(p)) : U32}:
  match p:
    case P.Pos{_, _, _, _, _}: {==}

def key(castle: Bool, s: Pawns.Layout, +p: P.Position) -> A.Key:
  Plane.fixed_key(castle, s, mobile(p), rights(p))

def child_key(castle: Bool, s: Pawns.Layout, p: P.Child) -> A.Key:
  match p:
    case P.Child{t, w, r, _, _}: Plane.fixed_key(castle, s, U32.or(U32.shl(U32.and(X.mobile(t), 262143)), C.choose(w, 1, 0)), r)

def child_exact(+castle: Bool, +s: Pawns.Layout, +p: P.Child) -> {child_key(castle, s, p) == key(castle, s, P.position(p)) : A.Key}:
  match p:
    case P.Child{+t, +w, +r, _, _}:
      %X.mobile_exact(t) : {child_key(castle, s, p) == Plane.fixed_key(castle, s, U32.or(U32.shl(U32.and(_, 262143)), C.choose(w, 1, 0)), r) : A.Key}
      {==}

def key_exact(+castle: Bool, +s: Pawns.Layout, +p: P.Position) -> {key(castle, s, p) == Plane.key(layout(castle, s), P.expand(p)) : A.Key}:
  %rights_exact(p) : {key(castle, s, p) == Plane.fixed_key(castle, s, Pawns.mobile(P.expand(p)), _) : A.Key}
  Equal.cong(U32, A.Key, v => Plane.fixed_key(castle, s, v, rights(p)), mobile(p), Pawns.mobile(P.expand(p)), mobile_exact(p))

# Only the fixed-pawn layout is needed in this loop. Test the placement
# once, even though both the candidate and board checks require it.
def candidate(+castle: Bool, +s: Pawns.Layout, +k: A.Key) -> Bool:
  +l = layout(castle, s)
  +b = A.low(Plane.board_key(l, k))
  Pawns.distinct(s, b) && Plane.flags(Plane.FixedPawns{s}, Plane.rights(l, k), b)

def permitted(on: Bool, p: P.Position) -> Bool:
  match on p:
    case False{} _: False{}
    case True{} P.Pos{+b, _, +r, _, _}: Sparse.castle(r, b) && Bool.not(V.legacy(Sparse.weight(b)))

def legal(on: Bool, +q: P.Position) -> Bool:
  match on:
    case False{}: False{}
    case True{}: permitted(True{}, q) && PreviousMover.sparse(q)

def usable(+c: Bool, +s: Pawns.Layout, +a: A.Key, q: P.Position) -> Bool:
  legal(candidate(c, s, a), q)

def permitted_exact(+distinct: Bool, +flags: Bool, +p: P.Position) ->
    {permitted(distinct && flags, p) == Four.gate(distinct && flags, u =>
      (distinct && Castle.consistent(P.expand(p))) && Bool.not(V.legacy(W.pieces(P.expand(p))))) : Bool}:
  match distinct flags p:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} P.Pos{+b, _, +r, _, _}:
      %Sparse.weight_exact(b) : {permitted(True{}, p) == Castle.on_board(r, B.expand(b)) && Bool.not(V.legacy(_)) : Bool}
      %Sparse.castle_exact(r, b) : {permitted(True{}, p) == _ && Bool.not(V.legacy(Sparse.weight(b))) : Bool}
      {==}

def available(+c: Bool, +s: Pawns.Layout, +a: A.Key, +q: P.Position) ->
    {permitted(candidate(c, s, a), q) == Four.gate(Plane.candidate(layout(c, s), a), u => Plane.available(layout(c, s), a, P.expand(q))) : Bool}:
  +l = layout(c, s)
  +b = A.low(Plane.board_key(l, a))
  permitted_exact(Pawns.distinct(s, b), Plane.flags(Plane.FixedPawns{s}, Plane.rights(l, a), b), q)

def included(+on: Bool, +q: P.Position, +inside: Bool, eq: {permitted(on, q) == Four.gate(on, u => inside) : Bool}) ->
    {legal(on, q) == Four.gate(on, u => inside && PreviousMover.safe(P.expand(q))) : Bool}:
  match on:
    case False{}: {==}
    case True{}:
      %eq : {legal(True{}, q) == _ && PreviousMover.safe(P.expand(q)) : Bool}
      %PreviousMover.sparse_exact(q) : {legal(True{}, q) == permitted(True{}, q) && _ : Bool}
      {==}

def usable_exact(+c: Bool, +s: Pawns.Layout, +a: A.Key, +q: P.Position) ->
    {usable(c, s, a, q) == Plane.usable(layout(c, s), a, P.expand(q)) : Bool}:
  included(candidate(c, s, a), q, Plane.available(layout(c, s), a, P.expand(q)), available(c, s, a, q))

def enabled(+castle: Bool, +s: Pawns.Layout, +k: A.Key) -> Bool:
  Check.active(~V.legacy, candidate(castle, s, k), target(castle, s, k, 64))

def selected(+on: Bool, +q: Fixed.Target) ->
    {Check.active(~V.legacy, on, q) == legal(on, P.sparse(q)) : Bool}:
  match on q:
    case False{} _: {==}
    case True{} Fixed.Target{_, _, _, _}: Check.active_exact(~V.legacy, q)

def enabled_exact(+castle: Bool, +s: Pawns.Layout, +k: A.Key) -> {enabled(castle, s, k) == Plane.enabled(layout(castle, s), k) : Bool}:
  +l = layout(castle, s)
  %decoded(castle, s, k, 64) : {enabled(castle, s, k) == Plane.usable(l, k, _) : Bool}
  +q = position(castle, s, k, 64)
  %Equal.sym(Bool, enabled(castle, s, k), usable(castle, s, k, q), selected(candidate(castle, s, k), target(castle, s, k, 64))) :
    {_ == Plane.usable(l, k, P.expand(q)) : Bool}
  usable_exact(castle, s, k, q)
