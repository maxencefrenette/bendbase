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
import ./kvk_move.bend as M
import ./pending_edges.bend as J
import ./table_address.bend as A

# Once the destination squares have been certified, compare just the
# remaining fields. The weight is available on the actual child.
def large(~small: Nat -> Bool, p: H.Board) -> Bool:
  match p:
    case H.Inline{x}: Bool.not(small(Check.weight(x)))
    case H.General{_}: False{}

def agrees(~small: Nat -> Bool, +v: Bool, +s: U32, p: P.Child) -> Bool:
  match p:
    case P.Child{t, +w, r, e, _}:
      (U32.is_eq(s, 0) && large(~small, t)) &&
        (I.yes({w == v : Bool}, I.same_bool(w, v)) && (U32.is_eq(r, s) && (U32.is_eq(e, 64) && True{})))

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

def enough(~small: Nat -> Bool, +a: H.Board, +b: F.Four, eq: {B.expand(H.cells(a)) == B.expand(F.as4(b)) : C.Board},
    ok: {large(~small, a) == True{} : Bool}) -> {Bool.not(small(Check.weight(b))) == True{} : Bool}:
  match a:
    case H.General{_}: Empty.absurd({Bool.not(small(Check.weight(b))) == True{} : Bool}, M.absurd_bool(ok))
    case H.Inline{+x}:
      %Equal.sym(Nat, Check.weight(b), W.board(B.expand(F.as4(b))), weight(b)) : {Bool.not(small(_)) == True{} : Bool}
      %eq : {Bool.not(small(W.board(_))) == True{} : Bool}
      %weight(x) : {Bool.not(small(_)) == True{} : Bool}
      ok

def usable(~small: Nat -> Bool, +a: H.Board, +b: F.Four, +v: Bool, +s: U32, +on: Bool,
    eq: {B.expand(H.cells(a)) == B.expand(F.as4(b)) : C.Board}, yes: {on == True{} : Bool},
    +ok: {U32.is_eq(s, 0) && large(~small, a) == True{} : Bool}) ->
    {Check.usable(~small, on, F.Target{b, v, s, 64}) == True{} : Bool}:
  +none = U32.is_eq(s, 0)
  +big = large(~small, a)
  %Equal.sym(Bool, on, True{}, yes) : {Check.usable(~small, _, F.Target{b, v, s, 64}) == True{} : Bool}
  %Equal.sym(Bool, none, True{}, K.and_left(none, big, ok)) :
    {Check.castle(_, s, b) && Bool.not(small(Check.weight(b))) == True{} : Bool}
  enough(~small, a, b, eq, K.and_right(none, big, ok))

def direct(~small: Nat -> Bool, +p: P.Child, +b: F.Four, +v: Bool, +s: U32, +on: Bool, +k: A.Key, +rest: J.Pending,
    +eq: {dense(p) == B.expand(F.as4(b)) : C.Board}, yes: {on == True{} : Bool},
    +ok: {agrees(~small, v, s, p) == True{} : Bool}) ->
    {D.link(~P.Position, ~P.Position, k, rest) ==
      J.quiet(p, k, Check.usable(~small, on, F.Target{b, v, s, 64}), Check.equal(p, F.Target{b, v, s, 64}), rest) : J.Pending}:
  match p:
    case P.Child{+a, +w, +r, +e, _}:
      +q = {F.Target{b, v, s, 64} : F.Target}
      +size = U32.is_eq(s, 0) && large(~small, a)
      +turn = I.yes({w == v : Bool}, I.same_bool(w, v))
      +state = U32.is_eq(r, s) && (U32.is_eq(e, 64) && True{})
      +go = usable(~small, a, b, v, s, on, eq, yes, K.and_left(size, turn && state, ok))
      +link = D.link(~P.Position, ~P.Position, k, rest)
      %Equal.sym(Bool, Check.usable(~small, on, q), True{}, go) :
        {link == J.quiet(p, k, _, Check.equal(p, q), rest) : J.Pending}
      %Equal.sym(Bool, Check.matches(a, b), True{}, matches(a, b, eq)) :
        {link == J.quiet(p, k, True{}, (_ && turn) && state, rest) : J.Pending}
      %Equal.sym(Bool, turn && state, True{}, K.and_right(size, turn && state, ok)) :
        {link == J.quiet(p, k, True{}, _, rest) : J.Pending}
      {==}
