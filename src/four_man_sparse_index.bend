import Base
import ../laws/move_rules.bend as C
import ./four_man_index.bend as I
import ./four_man_material.bend as M
import ./sparse_moves.bend as P
import ./sparse_board.bend as B
import ./occupied_squares.bend as S
import ./material_weight.bend as W
import ./castling.bend as Castle
import ./three_man_index.bend as Three
import ./kvk_move.bend as Move

def position(+pair: M.Pairing, +owner: Bool, +k: U32) -> P.Position:
  match k:
    case U32{+bits}:
      t = {B.EmptyRun{64n, B.End{}} : B.Board}
      kings = B.put(B.put(t, I.square(k, 1n), C.Man{True{}, C.King{}}), I.square(k, 7n), C.Man{False{}, C.King{}})
      a = B.put(kings, I.square(k, 13n), C.Man{owner, I.first_kind(pair)})
      P.Pos{B.put(a, I.square(k, 19n), C.Man{I.second_color(pair, owner), I.second_kind(pair)}), Three.bit(k, 1), U32.and(U32.shrn(k, 25n), 15), 64, 0n}

def decoded(+pair: M.Pairing, +owner: Bool, +k: U32) -> {P.expand(position(pair, owner, k)) == I.position(pair, owner, k, 0n) : C.Position}:
  match k:
    case U32{+bits}:
      +t = {B.EmptyRun{64n, B.End{}} : B.Board}
      +w = I.square(k, 1n)
      +b = I.square(k, 7n)
      +x = I.square(k, 13n)
      +y = I.square(k, 19n)
      +a = {C.Man{True{}, C.King{}} : C.Cell}
      +z = {C.Man{False{}, C.King{}} : C.Cell}
      +c = {C.Man{owner, I.first_kind(pair)} : C.Cell}
      +d = {C.Man{I.second_color(pair, owner), I.second_kind(pair)} : C.Cell}
      +wk = B.put(t, w, a)
      +ks = B.put(wk, b, z)
      +one = B.put(ks, x, c)
      +rights = U32.and(U32.shrn(k, 25n), 15)
      %B.put_exact(t, w, a) : {P.expand(position(pair, owner, k)) == C.Pos{C.put(C.put(C.put(_, b, z), x, c), y, d), Three.bit(k, 1), rights, 64, 0n} : C.Position}
      %B.put_exact(wk, b, z) : {P.expand(position(pair, owner, k)) == C.Pos{C.put(C.put(_, x, c), y, d), Three.bit(k, 1), rights, 64, 0n} : C.Position}
      %B.put_exact(ks, x, c) : {P.expand(position(pair, owner, k)) == C.Pos{C.put(_, y, d), Three.bit(k, 1), rights, 64, 0n} : C.Position}
      Equal.cong(C.Board, C.Position, v => C.Pos{v, Three.bit(k, 1), rights, 64, 0n}, B.expand(B.put(one, y, d)), C.put(B.expand(one), y, d), B.put_exact(one, y, d))

def next(+s: U32, +w: Bool, k: C.KindOfMan, +kind: C.KindOfMan, equal: Bool, +acc: U32) -> U32:
  match k:
    case C.King{}: C.choose(w, U32.or(acc, U32.shln(s, 1n)), U32.or(acc, U32.shln(s, 7n)))
    case man: I.put_extra(I.same(man, kind) && Bool.not(Three.bit(acc, 1073741824)) && (Bool.not(equal) || w), w, s, acc)

def scan(t: B.Board, +s: U32, +kind: C.KindOfMan, +equal: Bool, +acc: U32) -> U32:
  match t:
    case B.End{}: acc
    case B.EmptyRun{n, rest}: scan(rest, S.offset(n, s), kind, equal, acc)
    case B.Occupied{w, k, rest}: scan(rest, U32.inc(s), kind, equal, next(s, w, k, kind, equal, acc))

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
    case B.End{}: {==}
    case B.EmptyRun{+n, +rest}:
      +v = S.offset(n, s)
      Equal.trans(U32, scan(rest, v, kind, equal, acc), I.scan(B.expand(rest), v, kind, equal, acc), I.scan(B.expand(t), s, kind, equal, acc),
        scanned(rest, v, kind, equal, acc), skip(n, s, B.expand(rest), kind, equal, acc))
    case B.Occupied{+w, +k, +rest}:
      +a = next(s, w, k, kind, equal, acc)
      Equal.trans(U32, scan(rest, U32.inc(s), kind, equal, a), I.scan(B.expand(rest), U32.inc(s), kind, equal, a), I.scan(B.expand(t), s, kind, equal, acc),
        scanned(rest, U32.inc(s), kind, equal, a), man(s, w, k, kind, equal, acc, B.expand(rest)))

def key(+pair: M.Pairing, p: P.Position) -> U32:
  match p:
    case P.Pos{t, w, r, _, _}: scan(t, 0, I.first_kind(pair), I.equal_split(pair), U32.or(C.choose(w, 1, 0), U32.shln(U32.and(r, 15), 25n)))

def key_exact(+pair: M.Pairing, +p: P.Position) -> {key(pair, p) == I.key(pair, P.expand(p)) : U32}:
  match p:
    case P.Pos{+t, +w, +r, _, _}: scanned(t, 0, I.first_kind(pair), I.equal_split(pair), U32.or(C.choose(w, 1, 0), U32.shln(U32.and(r, 15), 25n)))

def agree_runs(equal: Bool, fast: Unit -> Bool, slow: Unit -> Bool) -> Bool:
  match equal:
    case True{}: fast(Unit{})
    case False{}: slow(Unit{})

def same_board(a: B.Board, b: B.Board) -> Bool:
  match a b:
    case B.End{} B.End{}: True{}
    case B.EmptyRun{+n, +x} B.EmptyRun{+m, +y}:
      agree_runs(Nat.is_eq(n, m), u => same_board(x, y), u => Three.boards_equal(B.expand(a), B.expand(b)))
    case B.Occupied{w, k, x} B.Occupied{v, j, y}: Three.cells_equal(C.Man{w, k}, C.Man{v, j}) && same_board(x, y)
    case _ _: Three.boards_equal(B.expand(a), B.expand(b))

def skip_both(+n: Nat, +a: C.Board, +b: C.Board) ->
    {Three.boards_equal(B.blanks(n, a), B.blanks(n, b)) == Three.boards_equal(a, b) : Bool}:
  match n:
    case 0n: {==}
    case 1n++j: skip_both(j, a, b)

def runs_exact(+on: Bool, +n: Nat, +m: Nat, +x: B.Board, +y: B.Board, ok: {Nat.is_eq(n, m) == on : Bool},
    eq: {same_board(x, y) == Three.boards_equal(B.expand(x), B.expand(y)) : Bool}) ->
    {agree_runs(on, u => same_board(x, y), u => Three.boards_equal(B.blanks(n, B.expand(x)), B.blanks(m, B.expand(y)))) == Three.boards_equal(B.blanks(n, B.expand(x)), B.blanks(m, B.expand(y))) : Bool}:
  match on:
    case False{}: {==}
    case True{}:
      %Three.clocks_agree(n, m, ok) : {same_board(x, y) == Three.boards_equal(B.blanks(n, B.expand(x)), B.blanks(_, B.expand(y))) : Bool}
      %Equal.sym(Bool, Three.boards_equal(B.blanks(n, B.expand(x)), B.blanks(n, B.expand(y))), Three.boards_equal(B.expand(x), B.expand(y)), skip_both(n, B.expand(x), B.expand(y))) :
        {same_board(x, y) == _ : Bool}
      eq

def same_exact(+a: B.Board, +b: B.Board) -> {same_board(a, b) == Three.boards_equal(B.expand(a), B.expand(b)) : Bool}:
  match a b:
    case B.EmptyRun{+n, +x} B.EmptyRun{+m, +y}: runs_exact(Nat.is_eq(n, m), n, m, x, y, {==}, same_exact(x, y))
    case B.Occupied{+w, +k, +x} B.Occupied{+v, +j, +y}:
      Equal.cong(Bool, Bool, z => Three.cells_equal(C.Man{w, k}, C.Man{v, j}) && z, same_board(x, y), Three.boards_equal(B.expand(x), B.expand(y)), same_exact(x, y))
    case B.End{} B.End{}: {==}
    case B.End{} B.EmptyRun{_, _}: {==}
    case B.End{} B.Occupied{_, _, _}: {==}
    case B.EmptyRun{_, _} B.End{}: {==}
    case B.EmptyRun{_, _} B.Occupied{_, _, _}: {==}
    case B.Occupied{_, _, _} B.End{}: {==}
    case B.Occupied{_, _, _} B.EmptyRun{_, _}: {==}

def weight(t: B.Board) -> Nat:
  match t:
    case B.End{}: 0n
    case B.EmptyRun{_, rest}: weight(rest)
    case B.Occupied{_, k, rest}: Nat.add(W.kind(k), weight(rest))

def empty_weight(+n: Nat, +b: C.Board) -> {W.board(B.blanks(n, b)) == W.board(b) : Nat}:
  match n:
    case 0n: {==}
    case 1n++j: empty_weight(j, b)

def weight_exact(+t: B.Board) -> {weight(t) == W.board(B.expand(t)) : Nat}:
  match t:
    case B.End{}: {==}
    case B.EmptyRun{+n, +r}:
      Equal.trans(Nat, weight(r), W.board(B.expand(r)), W.board(B.expand(t)), weight_exact(r), Equal.sym(Nat, W.board(B.expand(t)), W.board(B.expand(r)), empty_weight(n, B.expand(r))))
    case B.Occupied{_, +k, +r}: Equal.cong(Nat, Nat, v => Nat.add(W.kind(k), v), weight(r), W.board(B.expand(r)), weight_exact(r))

def castle(zero: Bool, r: U32, t: B.Board) -> Bool:
  match zero:
    case True{}: True{}
    case False{}: Castle.on_board(r, B.expand(t))

def castle_exact(+zero: Bool, +r: U32, +t: B.Board, ok: {U32.is_eq(r, 0) == zero : Bool}) -> {castle(zero, r, t) == Castle.on_board(r, B.expand(t)) : Bool}:
  match zero:
    case False{}: {==}
    case True{}:
      %Equal.sym(U32, r, 0, Move.eq_u32(r, 0, ok)) : {True{} == Castle.on_board(_, B.expand(t)) : Bool}
      {==}
