import Base
import ./bit_laws.bend as Bits
import ./kvk_move.bend as Move
import ../laws/move_rules.bend as C
import ./sparse_moves.bend as P
import ./sparse_board.bend as B
import ./fixed_move.bend as H
import ./fixed_index.bend as Fold
import ./occupied_squares.bend as S
import ./three_man_index.bend as I
import ./three_man_graph.bend as G

# The gaps and pieces identify the complete board without expanding it.
def compare(a: B.Board, b: B.Board, ok: Bool) -> Bool:
  match a b:
    case B.End{x} B.End{y}: ok && Nat.is_eq(x, y)
    case B.Occupied{x, w, k, t} B.Occupied{y, v, j, u}:
      compare(t, u, ok && Nat.is_eq(x, y) && I.cells_equal(C.Man{w, k}, C.Man{v, j}))
    case _ _: False{}

def equal_end(+x: Nat, +y: Nat) ->
    {Nat.is_eq(x, y) == I.boards_equal(B.blanks(x, []), B.blanks(y, [])) : Bool}:
  match x y:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n++i 1n++j: equal_end(i, j)

def beyond_left(-x: Bool, -y: Bool, pair: {False{} == x : Bool} & {False{} == y : Bool}) -> {False{} == x : Bool}:
  (a, _) = pair
  a

def beyond_right(-x: Bool, -y: Bool, pair: {False{} == x : Bool} & {False{} == y : Bool}) -> {False{} == y : Bool}:
  (_, b) = pair
  b

def beyond(+x: Nat, +y: Nat, +w: Bool, +k: C.KindOfMan, +t: C.Board) ->
    {False{} == I.boards_equal(B.blanks(x, []), B.blanks(y, C.Man{w, k} <> t)) : Bool} &
    {False{} == I.boards_equal(B.blanks(y, C.Man{w, k} <> t), B.blanks(x, [])) : Bool}:
  match x y:
    case 0n 0n: ({==}, {==})
    case 0n 1n+_: ({==}, {==})
    case 1n+_ 0n: ({==}, {==})
    case 1n++i 1n++j: beyond(i, j, w, k, t)

def equal_man(+x: Nat, +y: Nat, +w: Bool, +k: C.KindOfMan, +t: C.Board, +v: Bool, +j: C.KindOfMan, +u: C.Board) ->
    {Nat.is_eq(x, y) && (I.cells_equal(C.Man{w, k}, C.Man{v, j}) && I.boards_equal(t, u)) ==
     I.boards_equal(B.blanks(x, C.Man{w, k} <> t), B.blanks(y, C.Man{v, j} <> u)) : Bool}:
  match x y:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n++n 1n++m: equal_man(n, m, w, k, t, v, j, u)

def chain(+ok: Bool, +gap: Bool, +man: Bool, +rest: Bool) ->
    {ok && gap && man && rest == ok && (gap && (man && rest)) : Bool}:
  match ok gap:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def compared(+a: B.Board, +b: B.Board, +ok: Bool) ->
    {compare(a, b, ok) == ok && I.boards_equal(B.expand(a), B.expand(b)) : Bool}:
  match a b:
    case B.End{+x} B.End{+y}:
      %equal_end(x, y) : {ok && Nat.is_eq(x, y) == ok && _ : Bool}
      {==}
    case B.End{+x} B.Occupied{+y, +v, +j, +u}:
      off = beyond_left(I.boards_equal(B.expand(a), B.expand(b)), I.boards_equal(B.expand(b), B.expand(a)), beyond(x, y, v, j, B.expand(u)))
      %off : {False{} == ok && _ : Bool}
      Equal.sym(Bool, ok && False{}, False{}, Move.and_false(ok))
    case B.Occupied{+x, +w, +k, +t} B.End{+y}:
      off = beyond_right(I.boards_equal(B.expand(b), B.expand(a)), I.boards_equal(B.expand(a), B.expand(b)), beyond(y, x, w, k, B.expand(t)))
      %off : {False{} == ok && _ : Bool}
      Equal.sym(Bool, ok && False{}, False{}, Move.and_false(ok))
    case B.Occupied{+x, +w, +k, +t} B.Occupied{+y, +v, +j, +u}:
      +gap = Nat.is_eq(x, y)
      +man = I.cells_equal(C.Man{w, k}, C.Man{v, j})
      +tail = I.boards_equal(B.expand(t), B.expand(u))
      %equal_man(x, y, w, k, B.expand(t), v, j, B.expand(u)) : {compare(a, b, ok) == ok && _ : Bool}
      %chain(ok, gap, man, tail) : {compare(a, b, ok) == _ : Bool}
      compared(t, u, ok && gap && man)

def same_board(a: B.Board, b: B.Board) -> Bool: compare(a, b, True{})

def same_exact(+a: B.Board, +b: B.Board) -> {same_board(a, b) == I.boards_equal(B.expand(a), B.expand(b)) : Bool}:
  compared(a, b, True{})

def equal(p: P.Position, q: P.Position) -> Bool:
  match p q:
    case P.Pos{a, +w, r, e, _} P.Pos{b, +v, s, d, j}:
      (same_board(a, b) && I.yes({w == v : Bool}, I.same_bool(w, v))) &&
        (U32.is_eq(r, s) && (U32.is_eq(e, d) && Nat.is_eq(0n, j)))

def equal_exact(+p: P.Position, +q: P.Position) -> {equal(p, q) == I.same_position(G.clocked(P.expand(p), 0n), P.expand(q)) : Bool}:
  match p q:
    case P.Pos{+a, +w, +r, +e, _} P.Pos{+b, +v, +s, +d, +j}:
      Equal.cong(Bool, Bool, z => (z && I.yes({w == v : Bool}, I.same_bool(w, v))) && (U32.is_eq(r, s) && (U32.is_eq(e, d) && Nat.is_eq(0n, j))),
        same_board(a, b), I.boards_equal(B.expand(a), B.expand(b)), same_exact(a, b))

def piece(u: Unit, v: U32, w: Bool, k: C.KindOfMan, acc: U32) -> U32:
  U32.or(acc, I.piece_bits(C.Man{w, k}, v))

def done(acc: U32) -> U32: U32.or(acc, 0)

def bits(t: B.Board, s: U32, acc: U32) -> U32:
  Fold.scan(~Unit, ~piece, ~done, Unit{}, t, s, acc)

def mobile(t: H.Board) -> U32: Fold.read(~Unit, ~piece, ~done, Unit{}, t, 0)

def mobile_exact(+t: H.Board) -> {mobile(t) == bits(H.cells(t), 0, 0) : U32}:
  Fold.exact(~Unit, ~piece, ~done, Unit{}, t, 0)

def squares(t: B.Board, s: U32) -> U32: bits(t, s, 0)

def empty_squares(+n: Nat, +s: U32, +t: C.Board) -> {I.squares(t, S.offset(n, s)) == I.squares(B.blanks(n, t), s) : U32}:
  match n:
    case 0n: {==}
    case 1n++j:
      %Equal.sym(U32, U32.or(0, I.squares(B.blanks(j, t), U32.inc(s))), I.squares(B.blanks(j, t), U32.inc(s)), Bits.or_zero(I.squares(B.blanks(j, t), U32.inc(s)))) : {I.squares(t, S.offset(j, U32.inc(s))) == _ : U32}
      empty_squares(j, U32.inc(s), t)

def bits_exact(+t: B.Board, +s: U32, +acc: U32) -> {bits(t, s, acc) == U32.or(acc, I.squares(B.expand(t), s)) : U32}:
  match t:
    case B.End{+n}:
      %empty_squares(n, s, []) : {bits(t, s, acc) == U32.or(acc, _) : U32}
      {==}
    case B.Occupied{+n, +w, +k, +rest}:
      +v = S.offset(n, s)
      +m = {C.Man{w, k} : C.Cell}
      +flag = I.piece_bits(m, v)
      %empty_squares(n, s, m <> B.expand(rest)) : {bits(t, s, acc) == U32.or(acc, _) : U32}
      %Bits.combined(acc, flag, I.squares(B.expand(rest), U32.inc(v))) : {bits(t, s, acc) == _ : U32}
      bits_exact(rest, U32.inc(v), U32.or(acc, flag))

def squares_exact(+t: B.Board, +s: U32) -> {squares(t, s) == I.squares(B.expand(t), s) : U32}:
  %Bits.or_zero(I.squares(B.expand(t), s)) : {squares(t, s) == _ : U32}
  bits_exact(t, s, 0)
