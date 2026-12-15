import Base
import ../laws/move_rules.bend as C
import ./four_man_index.bend as I
import ./four_man_material.bend as M
import ./sparse_moves.bend as P
import ./sparse_board.bend as B
import ./fixed_index.bend as Fold
import ./fixed_board.bend as Fixed
import ./occupied_squares.bend as S
import ./material_weight.bend as W
import ./castling.bend as Castle
import ./three_man_index.bend as Three

def target(+pair: M.Pairing, +owner: Bool, +k: U32) -> Fixed.Target:
  slots = Fixed.slots(I.square(k, 1n), I.square(k, 7n), I.square(k, 13n), owner, I.first_kind(pair),
    I.square(k, 19n), I.second_color(pair, owner), I.second_kind(pair))
  Fixed.Target{slots, Three.bit(k, 1), U32.and(U32.shrn(k, 25n), 15), 64}

def position(pair: M.Pairing, owner: Bool, k: U32) -> P.Position:
  P.sparse(target(pair, owner, k))

def decoded(+pair: M.Pairing, +owner: Bool, +k: U32) -> {P.expand(position(pair, owner, k)) == I.position(pair, owner, k, 0n) : C.Position}:
  match k:
    case U32{+bits}:
      +rights = U32.and(U32.shrn(k, 25n), 15)
      %Fixed.four_exact(I.square(k, 1n), I.square(k, 7n), I.square(k, 13n), owner, I.first_kind(pair),
        I.square(k, 19n), I.second_color(pair, owner), I.second_kind(pair)) :
        {P.expand(position(pair, owner, k)) == C.Pos{_, Three.bit(k, 1), rights, 64, 0n} : C.Position}
      {==}

def next(+s: U32, +w: Bool, k: C.KindOfMan, +kind: C.KindOfMan, equal: Bool, +acc: U32) -> U32:
  match k:
    case C.King{}: C.choose(w, U32.or(acc, U32.shln(s, 1n)), U32.or(acc, U32.shln(s, 7n)))
    case man: I.put_extra(I.same(man, kind) && Bool.not(Three.bit(acc, 1073741824)) && (Bool.not(equal) || w), w, s, acc)

type Order is Data:
  By{first: C.KindOfMan, equal: Bool}

def piece(order: Order, v: U32, w: Bool, k: C.KindOfMan, acc: U32) -> U32:
  match order:
    case By{kind, equal}: next(v, w, k, kind, equal, acc)

def done(acc: U32) -> U32: acc

def scan(t: B.Board, s: U32, kind: C.KindOfMan, equal: Bool, acc: U32) -> U32:
  Fold.scan(~Order, ~piece, ~done, By{kind, equal}, t, s, acc)

def skip(+n: Nat, +s: U32, +b: C.Board, +kind: C.KindOfMan, +equal: Bool, +acc: U32) ->
    {I.scan(b, S.offset(n, s), kind, equal, acc) == I.scan(B.blanks(n, b), s, kind, equal, acc) : U32}:
  match n:
    case 0n: {==}
    case 1n++j: skip(j, U32.inc(s), b, kind, equal, acc)

def man(+s: U32, +w: Bool, +k: C.KindOfMan, +kind: C.KindOfMan, +equal: Bool, +acc: U32, +b: C.Board) ->
    {I.scan(b, U32.inc(s), kind, equal, next(s, w, k, kind, equal, acc)) == I.scan(C.Man{w, k} <> b, s, kind, equal, acc) : U32}:
  match w k:
    case True{} C.King{}: {==}
    case False{} C.King{}: {==}
    case True{} C.Queen{}: {==}
    case False{} C.Queen{}: {==}
    case True{} C.Rook{}: {==}
    case False{} C.Rook{}: {==}
    case True{} C.Bishop{}: {==}
    case False{} C.Bishop{}: {==}
    case True{} C.Knight{}: {==}
    case False{} C.Knight{}: {==}
    case True{} C.Pawn{}: {==}
    case False{} C.Pawn{}: {==}

def scanned(+t: B.Board, +s: U32, +kind: C.KindOfMan, +equal: Bool, +acc: U32) ->
    {scan(t, s, kind, equal, acc) == I.scan(B.expand(t), s, kind, equal, acc) : U32}:
  match t:
    case B.End{+n}: skip(n, s, [], kind, equal, acc)
    case B.Occupied{+n, +w, +k, +rest}:
      +v = S.offset(n, s)
      +a = next(v, w, k, kind, equal, acc)
      %skip(n, s, C.Man{w, k} <> B.expand(rest), kind, equal, acc) : {scan(t, s, kind, equal, acc) == _ : U32}
      %man(v, w, k, kind, equal, acc, B.expand(rest)) : {scan(t, s, kind, equal, acc) == _ : U32}
      scanned(rest, U32.inc(v), kind, equal, a)

def key(+pair: M.Pairing, p: P.Position) -> U32:
  match p:
    case P.Pos{t, w, r, _, _}: scan(t, 0, I.first_kind(pair), I.equal_split(pair), U32.or(C.choose(w, 1, 0), U32.shln(U32.and(r, 15), 25n)))

def child_key(+pair: M.Pairing, p: P.Child) -> U32:
  match p:
    case P.Child{t, w, r, _, _}:
      Fold.read(~Order, ~piece, ~done, By{I.first_kind(pair), I.equal_split(pair)}, t, U32.or(C.choose(w, 1, 0), U32.shln(U32.and(r, 15), 25n)))

def child_exact(+pair: M.Pairing, +p: P.Child) -> {child_key(pair, p) == key(pair, P.position(p)) : U32}:
  match p:
    case P.Child{+t, +w, +r, _, _}:
      Fold.exact(~Order, ~piece, ~done, By{I.first_kind(pair), I.equal_split(pair)}, t, U32.or(C.choose(w, 1, 0), U32.shln(U32.and(r, 15), 25n)))

def key_exact(+pair: M.Pairing, +p: P.Position) -> {key(pair, p) == I.key(pair, P.expand(p)) : U32}:
  match p:
    case P.Pos{+t, +w, +r, _, _}: scanned(t, 0, I.first_kind(pair), I.equal_split(pair), U32.or(C.choose(w, 1, 0), U32.shln(U32.and(r, 15), 25n)))

def count(t: B.Board, acc: Nat) -> Nat:
  match t:
    case B.End{_}: acc
    case B.Occupied{_, _, k, rest}: count(rest, Nat.add(acc, W.kind(k)))

def weight(t: B.Board) -> Nat: count(t, 0n)

def empty_weight(+n: Nat, +b: C.Board) -> {W.board(B.blanks(n, b)) == W.board(b) : Nat}:
  match n:
    case 0n: {==}
    case 1n++j: empty_weight(j, b)

def counted(+t: B.Board, +acc: Nat) -> {count(t, acc) == Nat.add(acc, W.board(B.expand(t))) : Nat}:
  match t:
    case B.End{+n}:
      %Equal.sym(Nat, W.board(B.expand(t)), 0n, empty_weight(n, [])) : {acc == Nat.add(acc, _) : Nat}
      Equal.sym(Nat, Nat.add(acc, 0n), acc, W.zero_right(acc))
    case B.Occupied{+n, +w, +k, +r}:
      +a = W.kind(k)
      +b = W.board(B.expand(r))
      %Equal.sym(Nat, W.board(B.expand(t)), Nat.add(a, b), empty_weight(n, C.Man{w, k} <> B.expand(r))) :
        {count(t, acc) == Nat.add(acc, _) : Nat}
      %W.assoc(acc, a, b) : {count(t, acc) == _ : Nat}
      counted(r, Nat.add(acc, a))

def weight_exact(+t: B.Board) -> {weight(t) == W.board(B.expand(t)) : Nat}: counted(t, 0n)

def side(+t: B.Board, +w: Bool, +rights: U32, k: U32, a: U32, b: U32) -> Bool:
  U32.is_eq(rights, 0) ||
    (C.owns(~C.is_king, w, B.at(t, k)) &&
     (U32.is_eq(U32.and(rights, 1), 0) || C.owns(~C.is_rook, w, B.at(t, a))) &&
     (U32.is_eq(U32.and(rights, 2), 0) || C.owns(~C.is_rook, w, B.at(t, b))))

def side_exact(+t: B.Board, +w: Bool, +r: U32, +k: U32, +a: U32, +b: U32) ->
    {side(t, w, r, k, a, b) == Castle.side(B.expand(t), w, r, k, a, b) : Bool}:
  +v = side(t, w, r, k, a, b)
  +left = U32.is_eq(U32.and(r, 1), 0)
  +right = U32.is_eq(U32.and(r, 2), 0)
  %B.at_exact(t, k) :
    {v == U32.is_eq(r, 0) || (C.owns(~C.is_king, w, _) && (left || C.owns(~C.is_rook, w, C.at(B.expand(t), a))) && (right || C.owns(~C.is_rook, w, C.at(B.expand(t), b)))) : Bool}
  %B.at_exact(t, a) :
    {v == U32.is_eq(r, 0) || (C.owns(~C.is_king, w, B.at(t, k)) && (left || C.owns(~C.is_rook, w, _)) && (right || C.owns(~C.is_rook, w, C.at(B.expand(t), b)))) : Bool}
  %B.at_exact(t, b) :
    {v == U32.is_eq(r, 0) || (C.owns(~C.is_king, w, B.at(t, k)) && (left || C.owns(~C.is_rook, w, B.at(t, a))) && (right || C.owns(~C.is_rook, w, _))) : Bool}
  {==}

def checked(none: Bool, +r: U32, +t: B.Board) -> Bool:
  match none:
    case True{}: True{}
    case False{}: side(t, True{}, U32.and(r, 3), 4, 0, 7) && side(t, False{}, U32.shrn(r, 2n), 60, 56, 63)

def castle(+r: U32, t: B.Board) -> Bool: checked(U32.is_eq(r, 0), r, t)

def checked_exact(+none: Bool, +r: U32, +t: B.Board) ->
    {checked(none, r, t) == Castle.checked(none, r, B.expand(t)) : Bool}:
  match none:
    case True{}: {==}
    case False{}:
      +a = U32.and(r, 3)
      +b = U32.shrn(r, 2n)
      +v = checked(False{}, r, t)
      %side_exact(t, True{}, a, 4, 0, 7) : {v == _ && Castle.side(B.expand(t), False{}, b, 60, 56, 63) : Bool}
      %side_exact(t, False{}, b, 60, 56, 63) : {v == side(t, True{}, a, 4, 0, 7) && _ : Bool}
      {==}

def castle_exact(+rights: U32, +t: B.Board) -> {castle(rights, t) == Castle.on_board(rights, B.expand(t)) : Bool}:
  checked_exact(U32.is_eq(rights, 0), rights, t)
