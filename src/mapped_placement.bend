import Base
import ../laws/move_rules.bend as C
import ./mapped_board.bend as B
import ./board_symmetry.bend as S
import ./square_range.bend as R
import ./king_safety.bend as K
import ./kvk_move.bend as Move
import ./material_weight.bend as W

# A color reflection exchanges the two kings. Pieces of the same kind
# may also change order when a decoder sorts their squares.
def vacant(+n: Nat, +i: Nat) ->
    {W.cell(List.replicate(C.Cell, n, C.Vacant{}), i) == C.Vacant{} : C.Cell}:
  match n i:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n++j 1n++k: vacant(j, k)

def blank() -> C.Board: List.replicate(C.Cell, 64n, C.Vacant{})

def empty_at(+f: U32, +r: Bool, +s: U32) ->
    {B.aligned(B.Boards{f, r, blank(), blank()}, s) == True{} : Bool}:
  +x = S.square(f, s)
  %Equal.sym(C.Cell, C.at(blank(), s), C.Vacant{}, vacant(64n, U32.to_nat(s))) :
    {B.related(f, r, _, C.at(blank(), x)) == True{} : Bool}
  %Equal.sym(C.Cell, C.at(blank(), x), C.Vacant{}, vacant(64n, U32.to_nat(x))) :
    {B.related(f, r, C.Vacant{}, _) == True{} : Bool}
  {==}

def empty(+f: U32, +r: Bool) -> B.Match(f, r, blank(), blank()):
  +p = {B.Boards{f, r, blank(), blank()} : B.Boards}
  ({==}, ({==}, ({==}, (64n, ({==}, R.prove(~B.Boards, ~B.aligned, 64n, p, {==}, +s => on => empty_at(f, r, s)))))))

def commute(+b: C.Board, +i: Nat, +j: Nat, +p: C.Cell, +q: C.Cell, ne: {Nat.is_eq(i, j) == False{} : Bool}) ->
    {W.set(W.set(b, i, p), j, q) == W.set(W.set(b, j, q), i, p) : C.Board}:
  match b i j:
    case Nil{} _ _: {==}
    case _ <> _ 0n 0n:
      Empty.absurd({W.set(W.set(b, i, p), j, q) == W.set(W.set(b, j, q), i, p) : C.Board},
        Move.absurd_bool(Equal.sym(Bool, True{}, False{}, ne)))
    case _ <> _ 0n 1n+_: {==}
    case _ <> _ 1n+_ 0n: {==}
    case +c <> +t 1n++x 1n++y:
      Equal.cong(C.Board, C.Board, tail => c <> tail, W.set(W.set(t, x, p), y, q), W.set(W.set(t, y, q), x, p), commute(t, x, y, p, q, ne))

def aligned(+f: U32, +r: Bool, +s: U32, +x: U32, +p: C.Cell, +q: C.Cell) -> Bool:
  (U32.is_lt(s, 64) && U32.is_eq(S.square(f, s), x)) && B.related(f, r, p, q)

def put(+f: U32, +g: U32, +r: Bool, +a: C.Board, +b: C.Board, +s: U32, +x: U32, +p: C.Cell, +q: C.Cell,
        ok: S.Good(f, g), boards: B.Match(f, r, a, b), +eq: {aligned(f, r, s, x, p, q) == True{} : Bool}) ->
    B.Match(f, r, C.put(a, s, p), C.put(b, x, q)):
  +same = U32.is_eq(S.square(f, s), x)
  +inside = U32.is_lt(s, 64)
  +pair = B.related(f, r, p, q)
  +sq = K.and_left(inside && same, pair, eq)
  +cell = K.and_right(inside && same, pair, eq)
  %Move.eq_u32(S.square(f, s), x, K.and_right(inside, same, sq)) : B.Match(f, r, C.put(a, s, p), C.put(b, _, q))
  %B.image(f, r, p, q, cell) : B.Match(f, r, C.put(a, s, p), C.put(b, S.square(f, s), _))
  B.put(f, g, r, a, b, s, p, ok, boards, K.and_left(inside, same, sq), B.allowed(f, r, p, q, cell))

def two(+f: U32, +r: Bool, +s: U32, +t: U32, +x: U32, +y: U32, +p: C.Cell, +q: C.Cell, +u: C.Cell, +v: C.Cell) -> Bool:
  aligned(f, r, s, x, p, u) && aligned(f, r, t, y, q, v)

def placed(+f: U32, +g: U32, +r: Bool, +a: C.Board, +b: C.Board, +s: U32, +t: U32, +x: U32, +y: U32,
           +p: C.Cell, +q: C.Cell, +u: C.Cell, +v: C.Cell, +ok: S.Good(f, g), boards: B.Match(f, r, a, b),
           +eq: {two(f, r, s, t, x, y, p, q, u, v) == True{} : Bool}) ->
    B.Match(f, r, C.put(C.put(a, s, p), t, q), C.put(C.put(b, x, u), y, v)):
  +l = aligned(f, r, s, x, p, u)
  +h = aligned(f, r, t, y, q, v)
  put(f, g, r, C.put(a, s, p), C.put(b, x, u), t, y, q, v, ok,
    put(f, g, r, a, b, s, x, p, u, ok, boards, K.and_left(l, h, eq)), K.and_right(l, h, eq))

def compare(swap: Bool, +f: U32, +r: Bool, +s: U32, +t: U32, +x: U32, +y: U32, +p: C.Cell, +q: C.Cell, +u: C.Cell, +v: C.Cell) -> Bool:
  match swap:
    case False{}: two(f, r, s, t, x, y, p, q, u, v)
    case True{}: Bool.not(S.same_index(x, y)) && two(f, r, s, t, y, x, p, q, v, u)

def compared(+swap: Bool, +f: U32, +g: U32, +r: Bool, +a: C.Board, +b: C.Board, +s: U32, +t: U32, +x: U32, +y: U32,
             +p: C.Cell, +q: C.Cell, +u: C.Cell, +v: C.Cell, +ok: S.Good(f, g), boards: B.Match(f, r, a, b),
             +eq: {compare(swap, f, r, s, t, x, y, p, q, u, v) == True{} : Bool}) ->
    B.Match(f, r, C.put(C.put(a, s, p), t, q), C.put(C.put(b, x, u), y, v)):
  match swap:
    case False{}: placed(f, g, r, a, b, s, t, x, y, p, q, u, v, ok, boards, eq)
    case True{}:
      +same = S.same_index(x, y)
      +test = two(f, r, s, t, y, x, p, q, v, u)
      +ne = K.not_true(same, K.and_left(Bool.not(same), test, eq))
      +comm = commute(b, U32.to_nat(x), U32.to_nat(y), u, v, ne)
      %Equal.sym(C.Board, C.put(C.put(b, x, u), y, v), C.put(C.put(b, y, v), x, u), comm) :
        B.Match(f, r, C.put(C.put(a, s, p), t, q), _)
      placed(f, g, r, a, b, s, t, y, x, p, q, v, u, ok, boards, K.and_right(Bool.not(same), test, eq))

def king(+white: Bool) -> C.Cell: C.Man{white, C.King{}}
