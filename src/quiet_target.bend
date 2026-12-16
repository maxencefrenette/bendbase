import Base
import ../laws/move_rules.bend as C
import ./fixed_board.bend as F
import ./fixed_move.bend as H
import ./fixed_target.bend as Check
import ./sparse_board.bend as B
import ./sparse_moves.bend as P
import ./sparse_index.bend as X
import ./mapped_board.bend as Mapped
import ./material_weight.bend as W
import ./four_man_sparse_index.bend as Sparse
import ./three_man_index.bend as I
import ./four_man_graph.bend as D
import ./king_safety.bend as K
import ./pending_edges.bend as J
import ./table_address.bend as A

# Check the scalar fields even when the motion proof supplies the board.
def fields(+v: Bool, +s: U32, +w: Bool, r: U32, e: U32) -> Bool:
  U32.is_eq(s,0) && (I.yes({w == v : Bool}, I.same_bool(w,v)) && (U32.is_eq(r,s) && (U32.is_eq(e,64) && True{})))

type Header is Data:
  Flags{turn: Bool, rights: U32, ep: U32}

def header(p: P.Child) -> Header:
  match p:
    case P.Child{_,w,r,e,_}: Flags{w,r,e}

def agrees(v: Bool, s: U32, p: Header) -> Bool:
  match p:
    case Flags{w,r,e}: fields(v,s,w,r,e)

def dense(p: P.Child) -> C.Board: C.board(P.expand(P.position(p)))

def same(+t: C.Board) -> {I.boards_equal(t, t) == True{} : Bool}:
  match t:
    case Nil{}: {==}
    case C.Vacant{} <> +tail: same(tail)
    case C.Man{+w, +k} <> +tail:
      +c = {C.Man{w, k} : C.Cell}
      %Equal.sym(Bool, I.cells_equal(c, c), True{}, Mapped.self(c)) :
        {_ && I.boards_equal(tail, tail) == True{} : Bool}
      same(tail)

def matches(+a: H.Board, +b: F.Four, eq: {B.expand(H.cells(a)) == B.expand(F.as4(b)) : C.Board}) ->
    {Check.matches(a, b) == True{} : Bool}:
  +x = H.cells(a)
  +y = F.as4(b)
  %Equal.sym(Bool, Check.matches(a, b), X.same_board(x, y), Check.matches_exact(a, b)) : {_ == True{} : Bool}
  %Equal.sym(Bool, X.same_board(x, y), I.boards_equal(B.expand(x), B.expand(y)), X.same_exact(x, y)) : {_ == True{} : Bool}
  %eq : {I.boards_equal(B.expand(x), _) == True{} : Bool}
  same(B.expand(x))

def weight(+b: F.Four) -> {Check.weight(b) == W.board(B.expand(F.as4(b))) : Nat}:
  Equal.trans(Nat, Check.weight(b), Sparse.weight(F.as4(b)), W.board(B.expand(F.as4(b))),
    Check.weight_exact(b), Sparse.weight_exact(F.as4(b)))

def enough(~small: Nat -> Bool, +t: C.Board, +b: F.Four,
    eq: {B.expand(F.as4(b)) == t : C.Board}, ok: {Bool.not(small(W.board(t))) == True{} : Bool}) ->
    {Bool.not(small(Check.weight(b))) == True{} : Bool}:
  %Equal.sym(Nat,Check.weight(b),W.board(B.expand(F.as4(b))),weight(b)) : {Bool.not(small(_)) == True{} : Bool}
  %Equal.sym(C.Board,B.expand(F.as4(b)),t,eq) : {Bool.not(small(W.board(_))) == True{} : Bool}
  ok

def usable(~small: Nat -> Bool, +b: F.Four, +v: Bool, +s: U32, +on: Bool, yes: {on == True{} : Bool},
    none: {U32.is_eq(s,0) == True{} : Bool}, big: {Bool.not(small(Check.weight(b))) == True{} : Bool}) ->
    {Check.usable(~small,on,F.Target{b,v,s,64}) == True{} : Bool}:
  %Equal.sym(Bool,on,True{},yes) : {Check.usable(~small,_,F.Target{b,v,s,64}) == True{} : Bool}
  %Equal.sym(Bool,U32.is_eq(s,0),True{},none) :
    {Check.castle(_,s,b) && Bool.not(small(Check.weight(b))) == True{} : Bool}
  big

def direct(~small: Nat -> Bool, +p: P.Child, +b: F.Four, +v: Bool, +s: U32, +on: Bool, +k: A.Key, +rest: J.Pending,
    +eq: {dense(p) == B.expand(F.as4(b)) : C.Board}, yes: {on == True{} : Bool},
    big: {Bool.not(small(Check.weight(b))) == True{} : Bool}, +ok: {agrees(v,s,header(p)) == True{} : Bool}) ->
    {D.link(~J.Reset, ~P.Position, k, rest) ==
      J.quiet(p, k, Check.usable(~small, on, F.Target{b, v, s, 64}), Check.equal(p, F.Target{b, v, s, 64}), rest) : J.Pending}:
  match p:
    case P.Child{+a, +w, +r, +e, _}:
      +q = {F.Target{b, v, s, 64} : F.Target}
      +size = U32.is_eq(s, 0)
      +turn = I.yes({w == v : Bool}, I.same_bool(w, v))
      +state = U32.is_eq(r, s) && (U32.is_eq(e, 64) && True{})
      +go = usable(~small,b,v,s,on,yes,K.and_left(size,turn && state,ok),big)
      +link = D.link(~J.Reset, ~P.Position, k, rest)
      %Equal.sym(Bool, Check.usable(~small, on, q), True{}, go) :
        {link == J.quiet(p, k, _, Check.equal(p, q), rest) : J.Pending}
      %Equal.sym(Bool, Check.matches(a, b), True{}, matches(a, b, eq)) :
        {link == J.quiet(p, k, True{}, (_ && turn) && state, rest) : J.Pending}
      %Equal.sym(Bool, turn && state, True{}, K.and_right(size, turn && state, ok)) :
        {link == J.quiet(p, k, True{}, _, rest) : J.Pending}
      {==}
