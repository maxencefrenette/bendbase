import Base
import ./mapped_placement.bend as Placed
import ./sparse_safety.bend as Safe
import ./symmetric_attacks.bend as Attack
import ../laws/move_rules.bend as C
import ../laws/laws.bend as L
import ./mapped_board.bend as B
import ./board_symmetry.bend as S
import ./symmetric_moves.bend as M
import ./symmetric_value.bend as Value
import ./king_safety.bend as K
import ./kvk_move.bend as Move
import ./four_man_index.bend as I
import ./four_man_material.bend as Material
import ./four_man_graph.bend as D
import ./four_man_value.bend as F
import ./three_man_index.bend as Index
import ./material_weight.bend as W
import ./table_address.bend as A

def first(layout: D.Layout) -> C.Cell:
  match layout:
    case D.Layout{p, owner, _}: C.Man{owner, I.first_kind(p)}

def second(layout: D.Layout) -> C.Cell:
  match layout:
    case D.Layout{+p, owner, _}: C.Man{I.second_color(p, owner), I.second_kind(p)}

def kings(+k: U32) -> C.Board:
  C.put(C.put(Placed.blank(), I.square(k, 1n), Placed.king(True{})), I.square(k, 7n), Placed.king(False{}))

def board(+s: D.Layout, +k: U32) -> C.Board:
  C.put(C.put(kings(k), I.square(k, 13n), first(s)), I.square(k, 19n), second(s))

def kings_ok(+f: U32, +r: Bool, +k: U32, +j: U32) -> Bool:
  Placed.compare(r, f, r, I.square(k, 1n), I.square(k, 7n), I.square(j, 1n), I.square(j, 7n),
    Placed.king(True{}), Placed.king(False{}), Placed.king(True{}), Placed.king(False{}))

def extras_ok(+f: U32, +r: Bool, +s: D.Layout, +t: D.Layout, +k: U32, +j: U32, swap: Bool) -> Bool:
  Placed.compare(swap, f, r, I.square(k, 13n), I.square(k, 19n), I.square(j, 13n), I.square(j, 19n),
    first(s), second(s), first(t), second(t))

def swap(+f: U32, +k: U32, +j: U32) -> Bool:
  U32.is_ne(S.square(f, I.square(k, 13n)), I.square(j, 13n))

def pieces(+f: U32, +r: Bool, +s: D.Layout, +t: D.Layout, +k: U32, +j: U32) -> Bool:
  kings_ok(f, r, k, j) && extras_ok(f, r, s, t, k, j, swap(f, k, j))

def matched(+f: U32, +g: U32, +r: Bool, +s: D.Layout, +t: D.Layout, +k: U32, +j: U32,
            +ok: S.Good(f, g), +eq: {pieces(f, r, s, t, k, j) == True{} : Bool}) ->
    B.Match(f, r, board(s, k), board(t, j)):
  +reorder = swap(f, k, j)
  +royal = kings_ok(f, r, k, j)
  +extra = extras_ok(f, r, s, t, k, j, reorder)
  +pair = Placed.compared(r, f, g, r, Placed.blank(), Placed.blank(), I.square(k, 1n), I.square(k, 7n), I.square(j, 1n), I.square(j, 7n),
    Placed.king(True{}), Placed.king(False{}), Placed.king(True{}), Placed.king(False{}), ok, Placed.empty(f, r), K.and_left(royal, extra, eq))
  Placed.compared(reorder, f, g, r, kings(k), kings(j), I.square(k, 13n), I.square(k, 19n), I.square(j, 13n), I.square(j, 19n),
    first(s), second(s), first(t), second(t), ok, pair, K.and_right(royal, extra, eq))

def rights(k: U32) -> U32: U32.and(U32.shrn(k, 25n), 15)
def turn(k: U32) -> Bool: Index.bit(k, 1)

def decode(+p: Material.Pairing, +w: Bool, +width: Nat, +k: U32, +h: Nat, no: {rights(k) == 0 : U32}) ->
    {I.position(p, w, k, h) == M.position(board(D.Layout{p, w, width}, k), turn(k), h, 64) : C.Position}:
  match k:
    case U32{_}:
      %Equal.sym(U32, rights(k), 0, no) :
        {C.Pos{board(D.Layout{p, w, width}, k), turn(k), _, 64, h} == M.position(board(D.Layout{p, w, width}, k), turn(k), h, 64) : C.Position}
      {==}

def decoded(+s: D.Layout, +k: A.Key, +h: Nat, no: {rights(D.raw(s, k)) == 0 : U32}) ->
    {D.position(s, k, h) == M.position(board(s, D.raw(s, k)), turn(D.raw(s, k)), h, 64) : C.Position}:
  match s:
    case D.Layout{+p, +w, +width}: decode(p, w, width, I.physical(width, p, w, A.low(k)), h, no)

def region(on: Bool, +b: C.Board, w: Bool) -> Bool:
  D.gate(on, u => Bool.not(W.single(W.board(b))) && Safe.safe(b, Bool.not(w)))

def ordinary(+s: D.Layout, +k: A.Key, +n: Nat, +h: Nat, +no: {rights(D.raw(s, k)) == 0 : U32}) ->
    {D.slot(s, n, h, k) == D.stored(region(D.candidates(s, k), board(s, D.raw(s, k)), turn(D.raw(s, k))),
      u => F.layer(n, M.position(board(s, D.raw(s, k)), turn(D.raw(s, k)), h, 64))) : L.WDL}:
  +raw = D.raw(s, k)
  +b = board(s, raw)
  +w = turn(raw)
  +on = region(D.candidates(s, k), b, w)
  %decoded(s, k, 0n, no) : {D.slot(s, n, h, k) == D.stored(D.gate(D.candidates(s, k), u => D.allowed(_)), u => F.layer(n, M.position(b, w, h, 64))) : L.WDL}
  %decoded(s, k, h, no) : {D.slot(s, n, h, k) == D.stored(D.enabled(s, k), u => F.layer(n, _)) : L.WDL}
  {==}

def flags(+r: Bool, +k: U32, +j: U32) -> Bool:
  (U32.is_eq(rights(k), 0) && U32.is_eq(rights(j), 0)) && S.same(B.color(r, turn(k)), turn(j))

def eligible(+f: U32, +r: Bool, +s: D.Layout, +t: D.Layout, +a: A.Key, +b: A.Key) -> Bool:
  +k = D.raw(s, a)
  +j = D.raw(t, b)
  (U32.is_lt(f, 8) && S.same(D.candidates(s, a), D.candidates(t, b))) &&
    (flags(r, k, j) && pieces(f, r, s, t, k, j))

def stored(+on: Bool, +x: L.WDL, +y: L.WDL, eq: {x == y : L.WDL}) -> {D.stored(on, u => x) == D.stored(on, u => y) : L.WDL}:
  match on:
    case True{}: eq
    case False{}: {==}

def previous_safe(+f: U32, +g: U32, +r: Bool, +x: C.Board, +y: C.Board, +w: Bool,
    +ok: S.Good(f, g), +boards: B.Match(f, r, x, y)) ->
    {Safe.safe(x, Bool.not(w)) == Safe.safe(y, Bool.not(B.color(r, w))) : Bool}:
  %Attack.opponent(r, w) : {Safe.safe(x, Bool.not(w)) == Safe.safe(y, _) : Bool}
  %Equal.sym(Bool, Safe.safe(x, Bool.not(w)), C.king_safe(64n, x, Bool.not(w)), Safe.safe_exact(x, Bool.not(w))) :
    {_ == Safe.safe(y, B.color(r, Bool.not(w))) : Bool}
  %Equal.sym(Bool, Safe.safe(y, B.color(r, Bool.not(w))), C.king_safe(64n, y, B.color(r, Bool.not(w))), Safe.safe_exact(y, B.color(r, Bool.not(w)))) :
    {C.king_safe(64n, x, Bool.not(w)) == _ : Bool}
  Attack.safe(f, g, r, x, y, Bool.not(w), ok, boards)

def region_equal(+f: U32, +g: U32, +r: Bool, +x: C.Board, +y: C.Board, +w: Bool, +l: Bool,
    +ok: S.Good(f, g), +boards: B.Match(f, r, x, y)) ->
    {region(l, x, w) == region(l, y, B.color(r, w)) : Bool}:
  %B.weight(f, r, x, y, boards) :
    {region(l, x, w) == D.gate(l, t => Bool.not(W.single(_)) && Safe.safe(y, Bool.not(B.color(r, w)))) : Bool}
  %previous_safe(f, g, r, x, y, w, ok, boards) :
    {region(l, x, w) == D.gate(l, t => Bool.not(W.single(W.board(x))) && _) : Bool}
  {==}

def scores(+f: U32, +g: U32, +r: Bool, +x: C.Board, +y: C.Board, +w: Bool, +v: Bool, +n: Nat, +h: Nat, +l: Bool, +u: Bool,
           +ok: S.Good(f, g), +boards: B.Match(f, r, x, y), side: {B.color(r, w) == v : Bool}, yes: {l == u : Bool}) ->
    {D.stored(region(l, x, w), t => F.layer(n, M.position(x, w, h, 64))) ==
     D.stored(region(u, y, v), t => F.layer(n, M.position(y, v, h, 64))) : L.WDL}:
  +on = region(l, x, w)
  +a = F.layer(n, M.position(x, w, h, 64))
  %yes : {D.stored(on, t => a) == D.stored(region(_, y, v), t => F.layer(n, M.position(y, v, h, 64))) : L.WDL}
  %side : {D.stored(on, t => a) == D.stored(region(l, y, _), t => F.layer(n, M.position(y, _, h, 64))) : L.WDL}
  %region_equal(f, g, r, x, y, w, l, ok, boards) :
    {D.stored(on, t => a) == D.stored(_, t => F.layer(n, M.position(y, B.color(r, w), h, 64))) : L.WDL}
  stored(on, a, F.layer(n, M.position(y, B.color(r, w), h, 64)), Value.four(n, f, g, r, x, y, w, h, 64, ok, boards))

def equal(+depth: Nat, +f: U32, +r: Bool, +s: D.Layout, +t: D.Layout, +a: A.Key, +b: A.Key, +n: Nat, +h: Nat,
          eq: {depth == 64n : Nat}, cert: {S.checked(depth) == True{} : Bool},
          +yes: {eligible(f, r, s, t, a, b) == True{} : Bool}) ->
    {D.slot(s, n, h, a) == D.slot(t, n, h, b) : L.WDL}:
  +k = D.raw(s, a)
  +j = D.raw(t, b)
  +l = D.candidates(s, a)
  +u = D.candidates(t, b)
  +first = U32.is_lt(f, 8) && S.same(l, u)
  +last = flags(r, k, j) && pieces(f, r, s, t, k, j)
  +head = K.and_left(first, last, yes)
  +tail = K.and_right(first, last, yes)
  +ok = S.certified(depth, eq, f, K.and_left(U32.is_lt(f, 8), S.same(l, u), head), cert)
  +same = S.agree(l, u, K.and_right(U32.is_lt(f, 8), S.same(l, u), head))
  +boards = matched(f, S.inverse(f), r, s, t, k, j, ok, K.and_right(flags(r, k, j), pieces(f, r, s, t, k, j), tail))
  +check = K.and_left(flags(r, k, j), pieces(f, r, s, t, k, j), tail)
  +p = U32.is_eq(rights(k), 0)
  +q = U32.is_eq(rights(j), 0)
  +z = S.same(B.color(r, turn(k)), turn(j))
  +zero = K.and_left(p && q, z, check)
  +side = S.agree(B.color(r, turn(k)), turn(j), K.and_right(p && q, z, check))
  +x = board(s, k)
  +y = board(t, j)
  +value = D.stored(region(l, x, turn(k)), c => F.layer(n, M.position(x, turn(k), h, 64)))
  +other = D.stored(region(u, y, turn(j)), c => F.layer(n, M.position(y, turn(j), h, 64)))
  %Equal.sym(L.WDL, D.slot(s, n, h, a), value, ordinary(s, a, n, h, Move.eq_u32(rights(k), 0, K.and_left(p, q, zero)))) :
    {_ == D.slot(t, n, h, b) : L.WDL}
  %Equal.sym(L.WDL, D.slot(t, n, h, b), other, ordinary(t, b, n, h, Move.eq_u32(rights(j), 0, K.and_right(p, q, zero)))) :
    {value == _ : L.WDL}
  scores(f, S.inverse(f), r, x, y, turn(k), turn(j), n, h, l, u, ok, boards, side, same)

def same_candidates(+f: U32, +r: Bool, +s: D.Layout, +t: D.Layout, +a: A.Key, +b: A.Key,
                    ok: {eligible(f, r, s, t, a, b) == True{} : Bool}) ->
    {D.candidates(s, a) == D.candidates(t, b) : Bool}:
  +k = D.raw(s, a)
  +j = D.raw(t, b)
  +x = U32.is_lt(f, 8)
  +y = S.same(D.candidates(s, a), D.candidates(t, b))
  S.agree(D.candidates(s, a), D.candidates(t, b), K.and_right(x, y, K.and_left(x && y, flags(r, k, j) && pieces(f, r, s, t, k, j), ok)))
