import Base
import ../laws/move_rules.bend as C
import ./kvk_move.bend as Move
import ./king_safety.bend as K
import ./four_man_material.bend as A

# The low 20 bits hold the squares, owner and turn. Four castling bits follow.
def kind_prefix(k: C.KindOfMan) -> U32:
  match k:
    case C.Bishop{}: 16777216
    case C.Knight{}: 33554432
    case C.Rook{}: 50331648
    case _: 0

def prefix(piece: A.Piece) -> U32:
  kind_prefix(A.kind(piece))

def decode(k: U32) -> C.KindOfMan:
  match k:
    case 1: C.Bishop{}
    case 2: C.Knight{}
    case 3: C.Rook{}
    case _: C.Queen{}

def extra_bits(piece: C.KindOfMan, color: Bool, s: U32) -> U32:
  U32.or(kind_prefix(piece), U32.or(C.choose(color, 262144, 0), U32.shln(s, 12n)))

def piece_bits(c: C.Cell, +s: U32) -> U32:
  match c:
    case C.Man{True{}, C.King{}}: s
    case C.Man{False{}, C.King{}}: U32.shln(s, 6n)
    case C.Man{color, C.Rook{}}: extra_bits(C.Rook{}, color, s)
    case C.Man{color, C.Queen{}}: extra_bits(C.Queen{}, color, s)
    case C.Man{color, C.Bishop{}}: extra_bits(C.Bishop{}, color, s)
    case C.Man{color, C.Knight{}}: extra_bits(C.Knight{}, color, s)
    case _: 0

def squares(board: C.Board, +s: U32) -> U32:
  match board:
    case Nil{}: 0
    case c <> t: U32.or(piece_bits(c, s), squares(t, U32.inc(s)))

def key(p: C.Position) -> U32:
  match p:
    case C.Pos{board, white, rights, _, _}:
      U32.or(squares(board, 0), U32.or(C.choose(white, 524288, 0), U32.shln(U32.and(rights, 15), 20n)))

def piece_code(k: U32) -> U32: U32.shrn(k, 24n)

def rights(k: U32) -> U32: U32.and(U32.shrn(k, 20n), 15)

def bit(+k: U32, mask: U32) -> Bool:
  U32.is_ne(U32.and(k, mask), 0)

# With one extra man, at most one of the four rights can exist.
def rook_right(+k: U32) -> U32:
  +white = bit(k, 262144)
  king = U32.and(C.choose(white, k, U32.shrn(k, 6n)), 63)
  corner = C.rook_bit(U32.and(U32.shrn(k, 12n), 63))
  C.choose(U32.is_eq(piece_code(k), 3) && U32.is_eq(king, C.choose(white, 4, 60)),
           U32.and(corner, C.choose(white, 3, 12)), 0)

def unpack(+k: U32, h: Nat) -> C.Position:
  +white = U32.and(k, 63)
  +black = U32.and(U32.shrn(k, 6n), 63)
  +extra = U32.and(U32.shrn(k, 12n), 63)
  board = List.replicate(C.Cell, 64n, C.Vacant{})
  kings = C.put(C.put(board, white, C.Man{True{}, C.King{}}), black, C.Man{False{}, C.King{}})
  C.Pos{C.put(kings, extra, C.Man{bit(k, 262144), decode(piece_code(k))}), bit(k, 524288), rights(k), 64, h}

def position(k: U32, h: Nat) -> C.Position:
  match k:
    case U32{bits}: unpack(U32{bits}, h)

def same_bool(+a: Bool, +b: Bool) -> Maybe<&2, {a == b : Bool}>:
  match a b:
    case True{} True{}: Some{{==}}
    case False{} False{}: Some{{==}}
    case _ _: None{}

def same_kind(+a: C.KindOfMan, +b: C.KindOfMan) -> Maybe<&2, {a == b : C.KindOfMan}>:
  match a b:
    case C.King{} C.King{}: Some{{==}}
    case C.Queen{} C.Queen{}: Some{{==}}
    case C.Rook{} C.Rook{}: Some{{==}}
    case C.Pawn{} C.Pawn{}: Some{{==}}
    case C.Bishop{} C.Bishop{}: Some{{==}}
    case C.Knight{} C.Knight{}: Some{{==}}
    case _ _: None{}

def same_man(+w: Bool, +v: Bool, +k: C.KindOfMan, +j: C.KindOfMan,
             colors: Maybe<&2, {w == v : Bool}>, kinds: Maybe<&2, {k == j : C.KindOfMan}>) ->
    Maybe<&2, {C.Man{w, k} == C.Man{v, j} : C.Cell}>:
  match colors kinds:
    case Some{c} Some{kind}:
      %c : Maybe<&2, {C.Man{w, k} == C.Man{_, j} : C.Cell}>
      %kind : Maybe<&2, {C.Man{w, k} == C.Man{w, _} : C.Cell}>
      Some{{==}}
    case _ _: None{}

def same_cell(+a: C.Cell, +b: C.Cell) -> Maybe<&2, {a == b : C.Cell}>:
  match a b:
    case C.Vacant{} C.Vacant{}: Some{{==}}
    case C.Man{+w, +k} C.Man{+v, +j}: same_man(w, v, k, j, same_bool(w, v), same_kind(k, j))
    case _ _: None{}

# Generation compares millions of canonical successors. Check their fields
# directly and reconstruct equality only in the proof of a successful hit.
def yes(-A: Data, x: Maybe<&2, A>) -> Bool:
  match x:
    case None{}: False{}
    case Some{_}: True{}

def witness(-A: Data, +x: Maybe<&2, A>, ok: {yes(A, x) == True{} : Bool}) -> A:
  match x:
    case None{}: Empty.absurd(A, Move.absurd_bool(ok))
    case Some{a}: a

def cells_equal(+a: C.Cell, +b: C.Cell) -> Bool:
  yes({a == b : C.Cell}, same_cell(a, b))

def boards_equal(a: C.Board, b: C.Board) -> Bool:
  match a b:
    case Nil{} Nil{}: True{}
    case C.Vacant{} <> t C.Vacant{} <> u: boards_equal(t, u)
    case C.Man{w, k} <> t C.Man{v, j} <> u: cells_equal(C.Man{w, k}, C.Man{v, j}) && boards_equal(t, u)
    case _ _: False{}

def boards_agree(+a: C.Board, +b: C.Board, +ok: {boards_equal(a, b) == True{} : Bool}) -> {a == b : C.Board}:
  match a b:
    case Nil{} Nil{}: {==}
    case C.Vacant{} <> +t C.Vacant{} <> +u: Equal.cong(C.Board, C.Board, xs => C.Vacant{} <> xs, t, u, boards_agree(t, u, ok))
    case C.Man{+w, +k} <> +t C.Man{+v, +j} <> +u:
      +c = {C.Man{w, k} : C.Cell}
      +d = {C.Man{v, j} : C.Cell}
      +head = cells_equal(c, d)
      +tail = boards_equal(t, u)
      eq = witness({c == d : C.Cell}, same_cell(c, d), K.and_left(head, tail, ok))
      %eq : {c <> t == _ <> u : C.Board}
      Equal.cong(C.Board, C.Board, xs => c <> xs, t, u, boards_agree(t, u, K.and_right(head, tail, ok)))
    case Nil{} _ <> _: Empty.absurd({a == b : C.Board}, Move.absurd_bool(ok))
    case _ <> _ Nil{}: Empty.absurd({a == b : C.Board}, Move.absurd_bool(ok))
    case C.Vacant{} <> _ C.Man{_, _} <> _: Empty.absurd({a == b : C.Board}, Move.absurd_bool(ok))
    case C.Man{_, _} <> _ C.Vacant{} <> _: Empty.absurd({a == b : C.Board}, Move.absurd_bool(ok))

def same_position(p: C.Position, q: C.Position) -> Bool:
  match p q:
    case C.Pos{a, +w, r, e, h} C.Pos{b, +v, s, d, j}:
      (boards_equal(a, b) && yes({w == v : Bool}, same_bool(w, v))) &&
        (U32.is_eq(r, s) && (U32.is_eq(e, d) && Nat.is_eq(h, j)))

def clocks_agree(+h: Nat, +j: Nat, ok: {Nat.is_eq(h, j) == True{} : Bool}) -> {h == j : Nat}:
  match h j:
    case 0n 0n: {==}
    case 1n++a 1n++b: Equal.cong(Nat, Nat, n => 1n+n, a, b, clocks_agree(a, b, ok))
    case 0n 1n+_: Empty.absurd({h == j : Nat}, Move.absurd_bool(ok))
    case 1n+_ 0n: Empty.absurd({h == j : Nat}, Move.absurd_bool(ok))

def positions_agree(+p: C.Position, +q: C.Position, +ok: {same_position(p, q) == True{} : Bool}) -> {p == q : C.Position}:
  match p q:
    case C.Pos{+a, +w, +r, +e, +h} C.Pos{+b, +v, +s, +d, +j}:
      +board = boards_equal(a, b)
      +turn = yes({w == v : Bool}, same_bool(w, v))
      +rights = U32.is_eq(r, s)
      +ep = U32.is_eq(e, d)
      +clock = Nat.is_eq(h, j)
      +men = K.and_left(board && turn, rights && (ep && clock), ok)
      +flags = K.and_right(board && turn, rights && (ep && clock), ok)
      +time = K.and_right(rights, ep && clock, flags)
      %boards_agree(a, b, K.and_left(board, turn, men)) : {p == C.Pos{_, v, s, d, j} : C.Position}
      %witness({w == v : Bool}, same_bool(w, v), K.and_right(board, turn, men)) : {p == C.Pos{a, _, s, d, j} : C.Position}
      %Move.eq_u32(r, s, K.and_left(rights, ep && clock, flags)) : {p == C.Pos{a, w, _, d, j} : C.Position}
      %Move.eq_u32(e, d, K.and_left(ep, clock, time)) : {p == C.Pos{a, w, r, _, j} : C.Position}
      %clocks_agree(h, j, K.and_right(ep, clock, time)) : {p == C.Pos{a, w, r, e, _} : C.Position}
      {==}
