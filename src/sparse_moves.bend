import Base
import ../laws/move_rules.bend as C
import ./sparse_board.bend as B
import ./sparse_attacks.bend as A
import ./board_attacks.bend as Dense
import ./occupied_squares.bend as S
import ./three_man_moves_fast.bend as F
import ./move_exact.bend as E

type Position is Data:
  Pos{board: B.Board, white: Bool, rights: U32, ep: U32, clock: Nat}

def expand(p: Position) -> C.Position:
  match p:
    case Pos{b, w, r, ep, h}: C.Pos{B.expand(b), w, r, ep, h}

type Row is Data:
  Played{move: C.Move, child: Position, zero: Bool}

def Rows() -> Data: List<&2, Row>

def result(r: Row) -> C.MoveResult:
  match r:
    case Played{m, q, zero}: C.Played{m, expand(q), zero}

def dense(xs: Rows) -> E.Rows:
  match xs:
    case Nil{}: []
    case x <> rest: result(x) <> dense(rest)

def append(xs: Rows, ys: Rows) -> Rows: List.append(&2, Row, xs, ys)

def appended(+xs: Rows, +ys: Rows) -> {dense(append(xs, ys)) == E.append(dense(xs), dense(ys)) : E.Rows}:
  match xs:
    case Nil{}: {==}
    case +x <> +rest: Equal.cong(E.Rows, E.Rows, q => result(x) <> q, dense(append(rest, ys)), E.append(dense(rest), dense(ys)), appended(rest, ys))

def castle(possible: Bool, board: B.Board, r: U32, w: Bool, a: U32, b: U32) -> Bool:
  match possible:
    case False{}: False{}
    case True{}: C.castle(B.expand(board), r, w, a, b)

def castle_exact(+on: Bool, +t: B.Board, +r: U32, +w: Bool, +a: U32, +b: U32) ->
    {castle(on, t, r, w, a, b) == Dense.castle(on, B.expand(t), r, w, a, b) : Bool}:
  match on:
    case False{}: {==}
    case True{}: {==}

def pawn_step(+t: B.Board, xs: S.Men, +w: Bool, +ep: U32, +a: U32, +b: U32) -> Bool:
  +empty = C.vacant(B.at(t, b))
  double = U32.is_eq(C.rank(a), C.choose(w, 1, 6)) && C.advance(w, a, b, 2)
  (U32.is_eq(C.file(a), C.file(b)) && empty && (C.advance(w, a, b, 1) || A.line(double, xs, a, b))) ||
    (C.attacks_from([], w, C.Pawn{}, a, b) && (Bool.not(empty) || (U32.is_eq(b, ep) && U32.is_eq(C.rank(a), C.choose(w, 4, 3)) &&
      C.owns(~C.is_pawn, Bool.not(w), B.at(t, C.beside(a, b))))))

def pawn_exact(+t: B.Board, +w: Bool, +ep: U32, +a: U32, +b: U32) ->
    {pawn_step(t, B.men(t), w, ep, a, b) == C.pawn_step(B.expand(t), w, ep, a, b) : Bool}:
  +d = U32.is_eq(C.rank(a), C.choose(w, 1, 6)) && C.advance(w, a, b, 2)
  +e = C.vacant(B.at(t, b))
  +capture = C.attacks_from([], w, C.Pawn{}, a, b) && (Bool.not(e) || (U32.is_eq(b, ep) && U32.is_eq(C.rank(a), C.choose(w, 4, 3)) && C.owns(~C.is_pawn, Bool.not(w), B.at(t, C.beside(a, b)))))
  %B.at_exact(t, b) : {pawn_step(t, B.men(t), w, ep, a, b) == (U32.is_eq(C.file(a), C.file(b)) && C.vacant(_) && (C.advance(w, a, b, 1) || (d && C.clear(B.expand(t), 0, a, b)))) || (C.attacks_from([], w, C.Pawn{}, a, b) && (Bool.not(C.vacant(_)) || (U32.is_eq(b, ep) && U32.is_eq(C.rank(a), C.choose(w, 4, 3)) && C.owns(~C.is_pawn, Bool.not(w), C.at(B.expand(t), C.beside(a, b)))))) : Bool}
  %B.at_exact(t, C.beside(a, b)) : {pawn_step(t, B.men(t), w, ep, a, b) == (U32.is_eq(C.file(a), C.file(b)) && e && (C.advance(w, a, b, 1) || (d && C.clear(B.expand(t), 0, a, b)))) || (C.attacks_from([], w, C.Pawn{}, a, b) && (Bool.not(e) || (U32.is_eq(b, ep) && U32.is_eq(C.rank(a), C.choose(w, 4, 3)) && C.owns(~C.is_pawn, Bool.not(w), _)))) : Bool}
  %A.line_exact(d, t, a, b) : {pawn_step(t, B.men(t), w, ep, a, b) == (U32.is_eq(C.file(a), C.file(b)) && e && (C.advance(w, a, b, 1) || _)) || capture : Bool}
  {==}

def pawn(on: Bool, t: B.Board, xs: S.Men, w: Bool, ep: U32, a: U32, b: U32) -> Bool:
  match on:
    case False{}: False{}
    case True{}: pawn_step(t, xs, w, ep, a, b)

def promoted_exact(+on: Bool, +t: B.Board, +w: Bool, +ep: U32, +a: U32, +b: U32) ->
    {pawn(on, t, B.men(t), w, ep, a, b) == Dense.pawn(on, B.expand(t), w, ep, a, b) : Bool}:
  match on:
    case False{}: {==}
    case True{}:
      Equal.trans(Bool, pawn_step(t, B.men(t), w, ep, a, b), C.pawn_step(B.expand(t), w, ep, a, b), Dense.pawn_step(B.expand(t), w, ep, a, b),
        pawn_exact(t, w, ep, a, b), Equal.sym(Bool, Dense.pawn_step(B.expand(t), w, ep, a, b), C.pawn_step(B.expand(t), w, ep, a, b), Dense.pawn_exact(B.expand(t), w, ep, a, b)))

def geometry(+t: B.Board, xs: S.Men, +r: U32, +w: Bool, ep: U32, +a: U32, +b: U32, +z: U32, k: C.KindOfMan) -> Bool:
  match k:
    case C.Pawn{}: pawn(Dense.promotion(w, b, z), t, xs, w, ep, a, b)
    case C.King{}: U32.is_eq(z, 0) && (C.attacks_from([], w, C.King{}, a, b) || castle(Dense.home_path(w, a, b, r), t, r, w, a, b))
    case other: U32.is_eq(z, 0) && A.attack(xs, w, other, a, b)

def piece_geometry(+t: B.Board, +r: U32, +w: Bool, +ep: U32, +a: U32, +b: U32, +z: U32, +k: C.KindOfMan) ->
    {U32.is_eq(z, 0) && A.attack(B.men(t), w, k, a, b) == U32.is_eq(z, 0) && Dense.attacks(B.expand(t), w, k, a, b) : Bool}:
  %Equal.sym(Bool, Dense.attacks(B.expand(t), w, k, a, b), C.attacks_from(B.expand(t), w, k, a, b), Dense.attacks_exact(B.expand(t), w, k, a, b)) : {U32.is_eq(z, 0) && A.attack(B.men(t), w, k, a, b) == U32.is_eq(z, 0) && _ : Bool}
  Equal.cong(Bool, Bool, v => U32.is_eq(z, 0) && v, A.attack(B.men(t), w, k, a, b), C.attacks_from(B.expand(t), w, k, a, b), A.attack_exact(t, w, k, a, b))

def geometry_exact(+t: B.Board, +r: U32, +w: Bool, +ep: U32, +a: U32, +b: U32, +z: U32, +k: C.KindOfMan) ->
    {geometry(t, B.men(t), r, w, ep, a, b, z, k) == Dense.geometry(B.expand(t), r, w, ep, a, b, z, k) : Bool}:
  match k:
    case C.Pawn{}: promoted_exact(Dense.promotion(w, b, z), t, w, ep, a, b)
    case C.King{}:
      +on = Dense.home_path(w, a, b, r)
      Equal.cong(Bool, Bool, v => U32.is_eq(z, 0) && (C.attacks_from([], w, C.King{}, a, b) || v), castle(on, t, r, w, a, b), Dense.castle(on, B.expand(t), r, w, a, b), castle_exact(on, t, r, w, a, b))
    case C.Queen{}: piece_geometry(t, r, w, ep, a, b, z, C.Queen{})
    case C.Rook{}: piece_geometry(t, r, w, ep, a, b, z, C.Rook{})
    case C.Bishop{}: piece_geometry(t, r, w, ep, a, b, z, C.Bishop{})
    case C.Knight{}: piece_geometry(t, r, w, ep, a, b, z, C.Knight{})

def move(+t: B.Board, a: U32, b: U32, c: C.Cell) -> B.Board: B.put(B.put(t, a, C.Vacant{}), b, c)

def moved(+t: B.Board, +a: U32, +b: U32, +c: C.Cell) ->
    {B.expand(move(t, a, b, c)) == C.put(C.put(B.expand(t), a, C.Vacant{}), b, c) : C.Board}:
  %B.put_exact(t, a, C.Vacant{}) : {B.expand(move(t, a, b, c)) == C.put(_, b, c) : C.Board}
  B.put_exact(B.put(t, a, C.Vacant{}), b, c)

def special(t: B.Board, w: Bool, +a: U32, +b: U32, castle_move: Bool, ep: Bool) -> B.Board:
  match castle_move ep:
    case True{} _: move(t, C.castle_rook(a, b), ((a + b) / 2 : U32), C.Man{w, C.Rook{}})
    case False{} True{}: B.put(t, C.beside(a, b), C.Vacant{})
    case False{} False{}: t

def special_exact(+t: B.Board, +w: Bool, +a: U32, +b: U32, +castle_move: Bool, +ep: Bool) ->
    {B.expand(special(t, w, a, b, castle_move, ep)) == C.special_squares(B.expand(t), w, a, b, castle_move, ep) : C.Board}:
  match castle_move ep:
    case True{} _: moved(t, C.castle_rook(a, b), ((a + b) / 2 : U32), C.Man{w, C.Rook{}})
    case False{} True{}: B.put_exact(t, C.beside(a, b), C.Vacant{})
    case False{} False{}: {==}

def after(+t: B.Board, +w: Bool, +k: C.KindOfMan, +a: U32, +b: U32, z: U32, dest: C.Cell) -> B.Board:
  castle_move = C.is_king(k) && U32.is_eq(C.delta(C.file(a), C.file(b)), 2)
  ep = C.is_pawn(k) && U32.is_ne(C.file(a), C.file(b)) && C.vacant(dest)
  special(move(t, a, b, C.landing(w, k, z)), w, a, b, castle_move, ep)

def after_exact(+t: B.Board, +w: Bool, +k: C.KindOfMan, +a: U32, +b: U32, +z: U32) ->
    {B.expand(after(t, w, k, a, b, z, B.at(t, b))) == C.after_piece(B.expand(t), w, k, a, b, z) : C.Board}:
  +on = C.is_king(k) && U32.is_eq(C.delta(C.file(a), C.file(b)), 2)
  +ep = C.is_pawn(k) && U32.is_ne(C.file(a), C.file(b)) && C.vacant(B.at(t, b))
  +c = C.landing(w, k, z)
  %B.at_exact(t, b) : {B.expand(after(t, w, k, a, b, z, B.at(t, b))) == C.special_squares(C.put(C.put(B.expand(t), a, C.Vacant{}), b, c), w, a, b, on, C.is_pawn(k) && U32.is_ne(C.file(a), C.file(b)) && C.vacant(_)) : C.Board}
  %moved(t, a, b, c) : {B.expand(after(t, w, k, a, b, z, B.at(t, b))) == C.special_squares(_, w, a, b, on, ep) : C.Board}
  special_exact(move(t, a, b, c), w, a, b, on, ep)

def play(+t: B.Board, +w: Bool, r: U32, h: Nat, +a: U32, +b: U32, +z: U32, +k: C.KindOfMan, +dest: C.Cell) -> Row:
  +zero = C.is_pawn(k) || Bool.not(C.vacant(dest))
  ep = C.choose(C.is_pawn(k) && C.advance(w, a, b, 2), ((a + b) / 2 : U32), 64)
  lost = (C.choose(C.is_king(k), C.choose(w, 3, 12), 0) .|. C.rook_bit(a) .|. C.rook_bit(b) : U32)
  Played{C.Step{a, b, z}, Pos{after(t, w, k, a, b, z, dest), Bool.not(w), U32.and(r, U32.not(lost)), ep, C.next_clock(h, zero)}, zero}

def played(+t: B.Board, +w: Bool, +r: U32, +h: Nat, +a: U32, +b: U32, +z: U32, +k: C.KindOfMan) ->
    {result(play(t, w, r, h, a, b, z, k, B.at(t, b))) == C.result(B.expand(t), w, r, h, a, b, z, k) : C.MoveResult}:
  +lost = (C.choose(C.is_king(k), C.choose(w, 3, 12), 0) .|. C.rook_bit(a) .|. C.rook_bit(b) : U32)
  +ep = C.choose(C.is_pawn(k) && C.advance(w, a, b, 2), ((a + b) / 2 : U32), 64)
  +dest = B.at(t, b)
  %after_exact(t, w, k, a, b, z) : {result(play(t, w, r, h, a, b, z, k, dest)) == C.Played{C.Step{a, b, z}, C.Pos{_, Bool.not(w), U32.and(r, U32.not(lost)), ep, C.next_clock(h, C.is_pawn(k) || Bool.not(C.vacant(C.at(B.expand(t), b))))}, C.is_pawn(k) || Bool.not(C.vacant(C.at(B.expand(t), b)))} : C.MoveResult}
  %B.at_exact(t, b) : {result(play(t, w, r, h, a, b, z, k, dest)) == C.Played{C.Step{a, b, z}, C.Pos{B.expand(after(t, w, k, a, b, z, dest)), Bool.not(w), U32.and(r, U32.not(lost)), ep, C.next_clock(h, C.is_pawn(k) || Bool.not(C.vacant(_)))}, C.is_pawn(k) || Bool.not(C.vacant(_))} : C.MoveResult}
  {==}

def guard(ok: Bool, f: Unit -> Rows) -> Rows:
  match ok:
    case True{}: f(Unit{})
    case False{}: []

def safe(+row: Row, w: Bool) -> Rows:
  match row:
    case Played{_, Pos{t, _, _, _, _}, _}: guard(A.safe(t, w), u => [row])

def guard_exact(+ok: Bool, left: Unit -> Rows, right: Unit -> E.Rows, eq: {dense(left(Unit{})) == right(Unit{}) : E.Rows}) ->
    {dense(guard(ok, left)) == F.guarded(ok, right) : E.Rows}:
  match ok:
    case False{}: {==}
    case True{}: eq

def safe_exact(+row: Row, +w: Bool) -> {dense(safe(row, w)) == F.checked(w, result(row)) : E.Rows}:
  match row:
    case Played{_, Pos{+b, _, _, _, _}, _}:
      %A.safe_exact(b, w) : {dense(safe(row, w)) == F.guarded(_, u => [result(row)]) : E.Rows}
      guard_exact(A.safe(b, w), u => [row], u => [result(row)], {==})

def attempt(+t: B.Board, xs: S.Men, +w: Bool, +r: U32, ep: U32, h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +z: U32, dest: C.Cell) -> Rows:
  guard(geometry(t, xs, r, w, ep, a, b, z, k), u => safe(play(t, w, r, h, a, b, z, k, dest), w))

def attempt_exact(+t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +z: U32) ->
    {dense(attempt(t, B.men(t), w, r, ep, h, a, b, k, z, B.at(t, b))) == F.attempt(True{}, B.expand(t), w, r, ep, h, a, b, k, z) : E.Rows}:
  +row = play(t, w, r, h, a, b, z, k, B.at(t, b))
  +geom = geometry(t, B.men(t), r, w, ep, a, b, z, k)
  %geometry_exact(t, r, w, ep, a, b, z, k) : {dense(attempt(t, B.men(t), w, r, ep, h, a, b, k, z, B.at(t, b))) == F.guarded(_, u => F.checked(w, C.result(B.expand(t), w, r, h, a, b, z, k))) : E.Rows}
  %played(t, w, r, h, a, b, z, k) : {dense(attempt(t, B.men(t), w, r, ep, h, a, b, k, z, B.at(t, b))) == F.guarded(geom, u => F.checked(w, _)) : E.Rows}
  guard_exact(geom, u => safe(row, w), u => F.checked(w, result(row)), safe_exact(row, w))

def codes(n: Nat, +t: B.Board, +xs: S.Men, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +dest: C.Cell) -> Rows:
  match n:
    case 0n: []
    case 1n++i: append(attempt(t, xs, w, r, ep, h, a, b, k, U32.from_nat(i), dest), codes(i, t, xs, w, r, ep, h, a, b, k, dest))

def codes_exact(+n: Nat, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan) ->
    {dense(codes(n, t, B.men(t), w, r, ep, h, a, b, k, B.at(t, b))) == F.alternatives(True{}, B.expand(t), w, r, ep, h, a, b, k, n) : E.Rows}:
  match n:
    case 0n: {==}
    case 1n++i:
      +q = attempt(t, B.men(t), w, r, ep, h, a, b, k, U32.from_nat(i), B.at(t, b))
      +rest = codes(i, t, B.men(t), w, r, ep, h, a, b, k, B.at(t, b))
      %Equal.sym(E.Rows, dense(append(q, rest)), E.append(dense(q), dense(rest)), appended(q, rest)) : {_ == F.alternatives(True{}, B.expand(t), w, r, ep, h, a, b, k, n) : E.Rows}
      F.join(dense(q), F.attempt(True{}, B.expand(t), w, r, ep, h, a, b, k, U32.from_nat(i)), dense(rest), F.alternatives(True{}, B.expand(t), w, r, ep, h, a, b, k, i), attempt_exact(t, w, r, ep, h, a, b, k, U32.from_nat(i)), codes_exact(i, t, w, r, ep, h, a, b, k))

def target(on: Bool, t: B.Board, xs: S.Men, w: Bool, r: U32, ep: U32, h: Nat, a: U32, b: U32, k: C.KindOfMan, dest: C.Cell) -> Rows:
  match on k:
    case False{} _: []
    case True{} C.Pawn{}: codes(5n, t, xs, w, r, ep, h, a, b, C.Pawn{}, dest)
    case True{} _: codes(1n, t, xs, w, r, ep, h, a, b, k, dest)

def target_exact(+on: Bool, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan) ->
    {dense(target(on, t, B.men(t), w, r, ep, h, a, b, k, B.at(t, b))) == F.options(on, B.expand(t), w, r, ep, h, a, b, k) : E.Rows}:
  match on k:
    case False{} _: {==}
    case True{} C.Pawn{}: codes_exact(5n, t, w, r, ep, h, a, b, C.Pawn{})
    case True{} C.Queen{}: codes_exact(1n, t, w, r, ep, h, a, b, C.Queen{})
    case True{} C.Rook{}: codes_exact(1n, t, w, r, ep, h, a, b, C.Rook{})
    case True{} C.Bishop{}: codes_exact(1n, t, w, r, ep, h, a, b, C.Bishop{})
    case True{} C.Knight{}: codes_exact(1n, t, w, r, ep, h, a, b, C.Knight{})
    case True{} C.King{}: codes_exact(1n, t, w, r, ep, h, a, b, C.King{})

def dests(n: Nat, +t: B.Board, +xs: S.Men, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +color: Bool, +k: C.KindOfMan) -> Rows:
  match n:
    case 0n: []
    case 1n++i:
      +b = U32.from_nat(i)
      +dest = B.at(t, b)
      on = (U32.is_lt(a, 64) && U32.is_lt(b, 64)) && (Bool.not(Bool.xor(w, color)) && C.target_ok(w, dest))
      append(target(on, t, xs, w, r, ep, h, a, b, k, dest), dests(i, t, xs, w, r, ep, h, a, color, k))

def dests_exact(+n: Nat, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +color: Bool, +k: C.KindOfMan) ->
    {dense(dests(n, t, B.men(t), w, r, ep, h, a, color, k)) == F.dests(U32.is_lt(a, 64), B.expand(t), w, r, ep, h, a, C.Man{color, k}, n) : E.Rows}:
  match n:
    case 0n: {==}
    case 1n++i:
      +b = U32.from_nat(i)
      +dest = B.at(t, b)
      +on = (U32.is_lt(a, 64) && U32.is_lt(b, 64)) && (Bool.not(Bool.xor(w, color)) && C.target_ok(w, dest))
      +q = target(on, t, B.men(t), w, r, ep, h, a, b, k, dest)
      +rest = dests(i, t, B.men(t), w, r, ep, h, a, color, k)
      +tail = F.dests(U32.is_lt(a, 64), B.expand(t), w, r, ep, h, a, C.Man{color, k}, i)
      %B.at_exact(t, b) : {dense(append(q, rest)) == E.append(F.options((U32.is_lt(a, 64) && U32.is_lt(b, 64)) && (Bool.not(Bool.xor(w, color)) && C.target_ok(w, _)), B.expand(t), w, r, ep, h, a, b, k), tail) : E.Rows}
      %Equal.sym(E.Rows, dense(append(q, rest)), E.append(dense(q), dense(rest)), appended(q, rest)) : {_ == E.append(F.options(on, B.expand(t), w, r, ep, h, a, b, k), tail) : E.Rows}
      F.join(dense(q), F.options(on, B.expand(t), w, r, ep, h, a, b, k), dense(rest), tail, target_exact(on, t, w, r, ep, h, a, b, k), dests_exact(i, t, w, r, ep, h, a, color, k))

def own(on: Bool, t: B.Board, xs: S.Men, w: Bool, r: U32, ep: U32, h: Nat, a: U32, color: Bool, k: C.KindOfMan) -> Rows:
  match on:
    case False{}: []
    case True{}: dests(64n, t, xs, w, r, ep, h, a, color, k)

def own_exact(+on: Bool, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +color: Bool, +k: C.KindOfMan) ->
    {dense(own(on, t, B.men(t), w, r, ep, h, a, color, k)) == F.own_source(on, B.expand(t), w, r, ep, h, a, color, k) : E.Rows}:
  match on:
    case False{}: {==}
    case True{}: dests_exact(64n, t, w, r, ep, h, a, color, k)

def from_men(xs: S.Men, +all: S.Men, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat) -> Rows:
  match xs:
    case Nil{}: []
    case S.Man{a, +color, k} <> rest: append(own(Bool.not(Bool.xor(w, color)), t, all, w, r, ep, h, a, color, k), from_men(rest, all, t, w, r, ep, h))

def from_exact(+xs: S.Men, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat) ->
    {dense(from_men(xs, B.men(t), t, w, r, ep, h)) == F.from_men(xs, B.expand(t), w, r, ep, h) : E.Rows}:
  match xs:
    case Nil{}: {==}
    case S.Man{+a, +color, +k} <> +rest:
      +on = Bool.not(Bool.xor(w, color))
      +q = own(on, t, B.men(t), w, r, ep, h, a, color, k)
      +s = from_men(rest, B.men(t), t, w, r, ep, h)
      %Equal.sym(E.Rows, dense(append(q, s)), E.append(dense(q), dense(s)), appended(q, s)) : {_ == F.from_men(xs, B.expand(t), w, r, ep, h) : E.Rows}
      F.join(dense(q), F.own_source(on, B.expand(t), w, r, ep, h, a, color, k), dense(s), F.from_men(rest, B.expand(t), w, r, ep, h), own_exact(on, t, w, r, ep, h, a, color, k), from_exact(rest, t, w, r, ep, h))

def moves(p: Position) -> Rows:
  match p:
    case Pos{+t, w, r, ep, h}:
      +xs = B.men(t)
      from_men(xs, xs, t, w, r, ep, h)

def exact(+p: Position) -> {dense(moves(p)) == F.all_moves(expand(p)) : E.Rows}:
  match p:
    case Pos{+t, +w, +r, +ep, +h}:
      %B.scanned(t, 64n, 0, []) : {dense(moves(p)) == F.from_men(_, B.expand(t), w, r, ep, h) : E.Rows}
      from_exact(B.men(t), t, w, r, ep, h)
