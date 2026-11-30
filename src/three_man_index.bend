import Base
import ../laws/move_rules.bend as C
import ./kvk_move.bend as Move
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

def same_cons(+a: C.Cell, +b: C.Cell, +t: C.Board, +u: C.Board,
              heads: Maybe<&2, {a == b : C.Cell}>, tails: Maybe<&2, {t == u : C.Board}>) ->
    Maybe<&2, {a <> t == b <> u : C.Board}>:
  match heads tails:
    case Some{head} Some{tail}:
      %head : Maybe<&2, {a <> t == _ <> u : C.Board}>
      %tail : Maybe<&2, {a <> t == a <> _ : C.Board}>
      Some{{==}}
    case _ _: None{}

def same_board(+a: C.Board, +b: C.Board) -> Maybe<&2, {a == b : C.Board}>:
  match a b:
    case Nil{} Nil{}: Some{{==}}
    case +x <> +t +y <> +u: same_cons(x, y, t, u, same_cell(x, y), same_board(t, u))
    case _ _: None{}

def same_succ(+x: Nat, +y: Nat, eq: Maybe<&2, {x == y : Nat}>) -> Maybe<&2, {1n+x == 1n+y : Nat}>:
  match eq:
    case None{}: None{}
    case Some{e}: Some{Equal.cong(Nat, Nat, n => 1n+n, x, y, e)}

def same_nat(+a: Nat, +b: Nat) -> Maybe<&2, {a == b : Nat}>:
  match a b:
    case 0n 0n: Some{{==}}
    case 1n++x 1n++y: same_succ(x, y, same_nat(x, y))
    case _ _: None{}

def word_match(+a: U32, +b: U32, +same: Bool, eq: {U32.is_eq(a, b) == same : Bool}) -> Maybe<&2, {a == b : U32}>:
  match same:
    case False{}: None{}
    case True{}: Some{Move.eq_u32(a, b, eq)}

def combine(+a: C.Board, +b: C.Board, +w: Bool, +v: Bool, +r: U32, +s: U32, +e: U32, +d: U32, +h: Nat, +j: Nat,
            boards: Maybe<&2, {a == b : C.Board}>, turns: Maybe<&2, {w == v : Bool}>, rights: Maybe<&2, {r == s : U32}>,
            eps: Maybe<&2, {e == d : U32}>, clocks: Maybe<&2, {h == j : Nat}>) ->
    Maybe<&2, {C.Pos{a, w, r, e, h} == C.Pos{b, v, s, d, j} : C.Position}>:
  match boards turns rights eps clocks:
    case Some{ba} Some{wv} Some{rs} Some{ed} Some{hj}:
      %ba : Maybe<&2, {C.Pos{a, w, r, e, h} == C.Pos{_, v, s, d, j} : C.Position}>
      %wv : Maybe<&2, {C.Pos{a, w, r, e, h} == C.Pos{a, _, s, d, j} : C.Position}>
      %rs : Maybe<&2, {C.Pos{a, w, r, e, h} == C.Pos{a, w, _, d, j} : C.Position}>
      %ed : Maybe<&2, {C.Pos{a, w, r, e, h} == C.Pos{a, w, r, _, j} : C.Position}>
      %hj : Maybe<&2, {C.Pos{a, w, r, e, h} == C.Pos{a, w, r, e, _} : C.Position}>
      Some{{==}}
    case _ _ _ _ _: None{}

def same(+p: C.Position, +q: C.Position) -> Maybe<&2, {p == q : C.Position}>:
  match p q:
    case C.Pos{+a, +w, +r, +e, +h} C.Pos{+b, +v, +s, +d, +j}:
      combine(a, b, w, v, r, s, e, d, h, j, same_board(a, b), same_bool(w, v), word_match(r, s, U32.is_eq(r, s), {==}),
              word_match(e, d, U32.is_eq(e, d), {==}), same_nat(h, j))
