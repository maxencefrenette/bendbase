import Base
import ./bit_laws.bend as Bits
import ./kvk_move.bend as Squares
import ./ray_masks.bend as M
import ./empty_target.bend as EmptyTarget
import ./unpinned.bend as Pin
import ./king_threats.bend as Threats
import ./board_safety.bend as Safety
import ./fixed_safety.bend as Check
import ./fixed_move.bend as H
import ../laws/laws.bend as L
import ./kvk_move.bend as Move
import ../laws/move_rules.bend as C
import ./sparse_board.bend as B
import ./move_targets.bend as Targets
import ./fixed_board.bend as Fixed
import ./sparse_attacks.bend as A
import ./board_attacks.bend as Dense
import ./occupied_squares.bend as S
import ./three_man_moves_fast.bend as F
import ./move_exact.bend as E

type Position is Data:
  Pos{board: B.Board, white: Bool, rights: U32, ep: U32, clock: Nat}

def sparse(t: Fixed.Target) -> Position:
  match t:
    case Fixed.Target{b, w, r, e}: Pos{Fixed.as4(b), w, r, e, 0n}

def expand(p: Position) -> C.Position:
  match p:
    case Pos{b, w, r, ep, h}: C.Pos{B.expand(b), w, r, ep, h}

type Child is Data:
  Child{board: H.Board, white: Bool, rights: U32, ep: U32, clock: Nat}

def position(q: Child) -> Position:
  match q:
    case Child{t, w, r, ep, h}: Pos{H.cells(t), w, r, ep, h}

type Row is Data:
  Played{move: C.Move, child: Child, zero: Bool}

def Rows() -> Data: List<&2, Row>

def result(r: Row) -> C.MoveResult:
  match r:
    case Played{m, q, zero}: C.Played{m, expand(position(q)), zero}

def dense(xs: Rows) -> E.Rows:
  match xs:
    case Nil{}: []
    case x <> rest: result(x) <> dense(rest)

def append(xs: Rows, ys: Rows) -> Rows: List.append(&2, Row, xs, ys)

def appended(+xs: Rows, +ys: Rows) -> {dense(append(xs, ys)) == E.append(dense(xs), dense(ys)) : E.Rows}:
  match xs:
    case Nil{}: {==}
    case +x <> +rest: Equal.cong(E.Rows, E.Rows, q => result(x) <> q, dense(append(rest, ys)), E.append(dense(rest), dense(ys)), appended(rest, ys))

# Check the home and transit squares on the same sparse board as the
# other moves. The ordinary king safety check covers the final square.
def castle(possible: Bool, +board: B.Board, r: U32, +w: Bool, +a: U32, +b: U32) -> Bool:
  match possible:
    case False{}: False{}
    case True{}:
      +xs = B.men(board)
      +rook = C.castle_rook(a, b)
      Dense.home_path(w, a, b, r) && C.owns(~C.is_rook, w, B.at(board, rook)) && A.clear_path(xs, a, rook, True{}) &&
        Bool.not(A.danger(xs, Bool.not(w), a)) && Bool.not(A.danger(xs, Bool.not(w), U32.div(U32.add(a, b), 2)))

def castle_exact(+on: Bool, +t: B.Board, +r: U32, +w: Bool, +a: U32, +b: U32) ->
    {castle(on, t, r, w, a, b) == Dense.castle(on, B.expand(t), r, w, a, b) : Bool}:
  match on:
    case False{}: {==}
    case True{}:
      +d = B.expand(t)
      +xs = B.men(t)
      +rook = C.castle_rook(a, b)
      +enemy = Bool.not(w)
      +mid = U32.div(U32.add(a, b), 2)
      +home = Dense.home_path(w, a, b, r)
      +own = C.owns(~C.is_rook, w, B.at(t, rook))
      +path = A.clear_path(xs, a, rook, True{})
      %B.at_exact(t, rook) : {castle(on, t, r, w, a, b) == home && C.owns(~C.is_rook, w, _) && C.clear(d, 0, a, rook) && Bool.not(C.attacked(d, 64n, enemy, a)) && Bool.not(C.attacked(d, 64n, enemy, mid)) : Bool}
      %A.line_exact(True{}, t, a, rook) : {castle(on, t, r, w, a, b) == home && own && _ && Bool.not(C.attacked(d, 64n, enemy, a)) && Bool.not(C.attacked(d, 64n, enemy, mid)) : Bool}
      %A.danger_exact(t, enemy, a) : {castle(on, t, r, w, a, b) == home && own && path && Bool.not(_) && Bool.not(C.attacked(d, 64n, enemy, mid)) : Bool}
      %A.danger_exact(t, enemy, mid) : {castle(on, t, r, w, a, b) == home && own && path && Bool.not(A.danger(xs, enemy, a)) && Bool.not(_) : Bool}
      {==}

def double(+w: Bool, +a: U32, b: U32) -> Bool:
  U32.is_eq(C.rank(a), C.choose(w, 1, 6)) && C.advance(w, a, b, 2)

def legal_pawn(+w: Bool, ep: U32, +a: U32, +b: U32, +empty: Bool, path: Bool, adjacent: C.Cell) -> Bool:
  (U32.is_eq(C.file(a), C.file(b)) && empty && (C.advance(w, a, b, 1) || path)) ||
    (A.attack([], w, C.Pawn{}, a, b) && (Bool.not(empty) || (U32.is_eq(b, ep) && U32.is_eq(C.rank(a), C.choose(w, 4, 3)) &&
      C.owns(~C.is_pawn, Bool.not(w), adjacent))))

def pawn_step(+t: B.Board, +w: Bool, +ep: U32, +a: U32, +b: U32) -> Bool:
  legal_pawn(w,ep,a,b,C.vacant(B.at(t,b)),Safety.line(double(w,a,b),t,a,b),B.at(t,C.beside(a,b)))

def pawn_exact(+t: B.Board, +w: Bool, +ep: U32, +a: U32, +b: U32) ->
    {pawn_step(t, w, ep, a, b) == C.pawn_step(B.expand(t), w, ep, a, b) : Bool}:
  +d = U32.is_eq(C.rank(a), C.choose(w, 1, 6)) && C.advance(w, a, b, 2)
  +e = C.vacant(B.at(t, b))
  +capture = A.attack([], w, C.Pawn{}, a, b) && (Bool.not(e) || (U32.is_eq(b, ep) && U32.is_eq(C.rank(a), C.choose(w, 4, 3)) && C.owns(~C.is_pawn, Bool.not(w), B.at(t, C.beside(a, b)))))
  %B.at_exact(t, b) : {pawn_step(t, w, ep, a, b) == (U32.is_eq(C.file(a), C.file(b)) && C.vacant(_) && (C.advance(w, a, b, 1) || (d && C.clear(B.expand(t), 0, a, b)))) || (A.attack([], w, C.Pawn{}, a, b) && (Bool.not(C.vacant(_)) || (U32.is_eq(b, ep) && U32.is_eq(C.rank(a), C.choose(w, 4, 3)) && C.owns(~C.is_pawn, Bool.not(w), C.at(B.expand(t), C.beside(a, b)))))) : Bool}
  %B.at_exact(t, C.beside(a, b)) : {pawn_step(t, w, ep, a, b) == (U32.is_eq(C.file(a), C.file(b)) && e && (C.advance(w, a, b, 1) || (d && C.clear(B.expand(t), 0, a, b)))) || (A.attack([], w, C.Pawn{}, a, b) && (Bool.not(e) || (U32.is_eq(b, ep) && U32.is_eq(C.rank(a), C.choose(w, 4, 3)) && C.owns(~C.is_pawn, Bool.not(w), _)))) : Bool}
  %Equal.trans(Bool, Safety.line(d, t, a, b), A.line(d, B.men(t), a, b), d && C.clear(B.expand(t), 0, a, b), Safety.line_exact(d, t, a, b), A.line_exact(d, t, a, b)) : {pawn_step(t, w, ep, a, b) == (U32.is_eq(C.file(a), C.file(b)) && e && (C.advance(w, a, b, 1) || _)) || capture : Bool}
  {==}

def pawn(on: Bool, t: B.Board, w: Bool, ep: U32, a: U32, b: U32) -> Bool:
  match on:
    case False{}: False{}
    case True{}: pawn_step(t, w, ep, a, b)

def promoted_exact(+on: Bool, +t: B.Board, +w: Bool, +ep: U32, +a: U32, +b: U32) ->
    {pawn(on, t, w, ep, a, b) == Dense.pawn(on, B.expand(t), w, ep, a, b) : Bool}:
  match on:
    case False{}: {==}
    case True{}:
      Equal.trans(Bool, pawn_step(t, w, ep, a, b), C.pawn_step(B.expand(t), w, ep, a, b), Dense.pawn_step(B.expand(t), w, ep, a, b),
        pawn_exact(t, w, ep, a, b), Equal.sym(Bool, Dense.pawn_step(B.expand(t), w, ep, a, b), C.pawn_step(B.expand(t), w, ep, a, b), Dense.pawn_exact(B.expand(t), w, ep, a, b)))

def geometry(+t: B.Board, +r: U32, +w: Bool, ep: U32, +a: U32, +b: U32, +z: U32, k: C.KindOfMan) -> Bool:
  match k:
    case C.Pawn{}: pawn(Dense.promotion(w, b, z), t, w, ep, a, b)
    case C.King{}: U32.is_eq(z, 0) && (A.attack([], w, C.King{}, a, b) || castle(Dense.home_path(w, a, b, r), t, r, w, a, b))
    case other: U32.is_eq(z, 0) && Safety.attack(t, w, other, a, b)

def piece_geometry(+t: B.Board, +r: U32, +w: Bool, +ep: U32, +a: U32, +b: U32, +z: U32, +k: C.KindOfMan) ->
    {U32.is_eq(z, 0) && Safety.attack(t, w, k, a, b) == U32.is_eq(z, 0) && Dense.attacks(B.expand(t), w, k, a, b) : Bool}:
  %Equal.sym(Bool, Dense.attacks(B.expand(t), w, k, a, b), C.attacks_from(B.expand(t), w, k, a, b), Dense.attacks_exact(B.expand(t), w, k, a, b)) : {U32.is_eq(z, 0) && Safety.attack(t, w, k, a, b) == U32.is_eq(z, 0) && _ : Bool}
  Equal.cong(Bool, Bool, v => U32.is_eq(z, 0) && v, Safety.attack(t, w, k, a, b), C.attacks_from(B.expand(t), w, k, a, b), Equal.trans(Bool, Safety.attack(t, w, k, a, b), A.attack(B.men(t), w, k, a, b), C.attacks_from(B.expand(t), w, k, a, b), Safety.attacks(t, w, k, a, b), A.attack_exact(t, w, k, a, b)))

def geometry_exact(+t: B.Board, +r: U32, +w: Bool, +ep: U32, +a: U32, +b: U32, +z: U32, +k: C.KindOfMan) ->
    {geometry(t, r, w, ep, a, b, z, k) == Dense.geometry(B.expand(t), r, w, ep, a, b, z, k) : Bool}:
  match k:
    case C.Pawn{}: promoted_exact(Dense.promotion(w, b, z), t, w, ep, a, b)
    case C.King{}:
      +on = Dense.home_path(w, a, b, r)
      Equal.cong(Bool, Bool, v => U32.is_eq(z, 0) && (A.attack([], w, C.King{}, a, b) || v), castle(on, t, r, w, a, b), Dense.castle(on, B.expand(t), r, w, a, b), castle_exact(on, t, r, w, a, b))
    case C.Queen{}: piece_geometry(t, r, w, ep, a, b, z, C.Queen{})
    case C.Rook{}: piece_geometry(t, r, w, ep, a, b, z, C.Rook{})
    case C.Bishop{}: piece_geometry(t, r, w, ep, a, b, z, C.Bishop{})
    case C.Knight{}: piece_geometry(t, r, w, ep, a, b, z, C.Knight{})

def special(t: H.Board, w: Bool, +a: U32, +b: U32, castle_move: Bool, ep: Bool) -> H.Board:
  match castle_move ep:
    case True{} _: H.move(H.cells(t), C.castle_rook(a, b), ((a + b) / 2 : U32), C.Man{w, C.Rook{}})
    case False{} True{}: H.General{B.put(H.cells(t), C.beside(a, b), C.Vacant{})}
    case False{} False{}: t

def special_exact(+t: H.Board, +w: Bool, +a: U32, +b: U32, +castle_move: Bool, +ep: Bool) ->
    {B.expand(H.cells(special(t, w, a, b, castle_move, ep))) == C.special_squares(B.expand(H.cells(t)), w, a, b, castle_move, ep) : C.Board}:
  match castle_move ep:
    case True{} _: H.moved(H.cells(t), C.castle_rook(a, b), ((a + b) / 2 : U32), C.Man{w, C.Rook{}})
    case False{} True{}: B.put_exact(H.cells(t), C.beside(a, b), C.Vacant{})
    case False{} False{}: {==}

def place(start: H.Cleared, +w: Bool, +k: C.KindOfMan, +a: U32, +b: U32, z: U32, dest: C.Cell) -> H.Board:
  castle_move = C.is_king(k) && U32.is_eq(C.delta(C.file(a), C.file(b)), 2)
  ep = C.is_pawn(k) && U32.is_ne(C.file(a), C.file(b)) && C.vacant(dest)
  special(H.land(start, b, C.landing(w, k, z)), w, a, b, castle_move, ep)

def after(+t: B.Board, w: Bool, k: C.KindOfMan, +a: U32, b: U32, z: U32, dest: C.Cell) -> H.Board:
  place(H.lift(t, a), w, k, a, b, z, dest)

def after_exact(+t: B.Board, +w: Bool, +k: C.KindOfMan, +a: U32, +b: U32, +z: U32) ->
    {B.expand(H.cells(after(t, w, k, a, b, z, B.at(t, b)))) == C.after_piece(B.expand(t), w, k, a, b, z) : C.Board}:
  +on = C.is_king(k) && U32.is_eq(C.delta(C.file(a), C.file(b)), 2)
  +ep = C.is_pawn(k) && U32.is_ne(C.file(a), C.file(b)) && C.vacant(B.at(t, b))
  +c = C.landing(w, k, z)
  %B.at_exact(t, b) : {B.expand(H.cells(after(t, w, k, a, b, z, B.at(t, b)))) == C.special_squares(C.put(C.put(B.expand(t), a, C.Vacant{}), b, c), w, a, b, on, C.is_pawn(k) && U32.is_ne(C.file(a), C.file(b)) && C.vacant(_)) : C.Board}
  %H.moved(t, a, b, c) : {B.expand(H.cells(after(t, w, k, a, b, z, B.at(t, b)))) == C.special_squares(_, w, a, b, on, ep) : C.Board}
  special_exact(H.move(t, a, b, c), w, a, b, on, ep)

def make(start: H.Cleared, +w: Bool, r: U32, h: Nat, +a: U32, +b: U32, +z: U32, +k: C.KindOfMan, +dest: C.Cell) -> Row:
  +zero = C.is_pawn(k) || Bool.not(C.vacant(dest))
  ep = C.choose(C.is_pawn(k) && C.advance(w, a, b, 2), ((a + b) / 2 : U32), 64)
  lost = (C.choose(C.is_king(k), C.choose(w, 3, 12), 0) .|. C.rook_bit(a) .|. C.rook_bit(b) : U32)
  Played{C.Step{a, b, z}, Child{place(start, w, k, a, b, z, dest), Bool.not(w), U32.and(r, U32.not(lost)), ep, C.next_clock(h, zero)}, zero}

def play(+t: B.Board, w: Bool, r: U32, h: Nat, +a: U32, b: U32, z: U32, k: C.KindOfMan, dest: C.Cell) -> Row:
  make(H.lift(t, a), w, r, h, a, b, z, k, dest)

def played(+t: B.Board, +w: Bool, +r: U32, +h: Nat, +a: U32, +b: U32, +z: U32, +k: C.KindOfMan) ->
    {result(play(t, w, r, h, a, b, z, k, B.at(t, b))) == C.result(B.expand(t), w, r, h, a, b, z, k) : C.MoveResult}:
  +lost = (C.choose(C.is_king(k), C.choose(w, 3, 12), 0) .|. C.rook_bit(a) .|. C.rook_bit(b) : U32)
  +ep = C.choose(C.is_pawn(k) && C.advance(w, a, b, 2), ((a + b) / 2 : U32), 64)
  +dest = B.at(t, b)
  %after_exact(t, w, k, a, b, z) : {result(play(t, w, r, h, a, b, z, k, dest)) == C.Played{C.Step{a, b, z}, C.Pos{_, Bool.not(w), U32.and(r, U32.not(lost)), ep, C.next_clock(h, C.is_pawn(k) || Bool.not(C.vacant(C.at(B.expand(t), b))))}, C.is_pawn(k) || Bool.not(C.vacant(C.at(B.expand(t), b)))} : C.MoveResult}
  %B.at_exact(t, b) : {result(play(t, w, r, h, a, b, z, k, dest)) == C.Played{C.Step{a, b, z}, C.Pos{B.expand(H.cells(after(t, w, k, a, b, z, dest))), Bool.not(w), U32.and(r, U32.not(lost)), ep, C.next_clock(h, C.is_pawn(k) || Bool.not(C.vacant(_)))}, C.is_pawn(k) || Bool.not(C.vacant(_))} : C.MoveResult}
  {==}

def guard(ok: Bool, f: Unit -> Rows) -> Rows:
  match ok:
    case True{}: f(Unit{})
    case False{}: []

def safe(+row: Row, w: Bool) -> Rows:
  match row:
    case Played{_, Child{t, _, _, _, _}, _}: guard(Check.safe(t, w), u => [row])

def guard_exact(+ok: Bool, left: Unit -> Rows, right: Unit -> E.Rows, eq: {dense(left(Unit{})) == right(Unit{}) : E.Rows}) ->
    {dense(guard(ok, left)) == F.guarded(ok, right) : E.Rows}:
  match ok:
    case False{}: {==}
    case True{}: eq

def safe_exact(+row: Row, +w: Bool) -> {dense(safe(row, w)) == F.checked(w, result(row)) : E.Rows}:
  match row:
    case Played{_, Child{+b, _, _, _, _}, _}:
      %Check.safe_exact(b, w) : {dense(safe(row, w)) == F.guarded(_, u => [result(row)]) : E.Rows}
      guard_exact(Check.safe(b, w), u => [row], u => [result(row)], {==})

def attempt(+t: B.Board, +w: Bool, +r: U32, ep: U32, h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +z: U32, dest: C.Cell) -> Rows:
  guard(geometry(t, r, w, ep, a, b, z, k), u => safe(play(t, w, r, h, a, b, z, k, dest), w))

def attempt_exact(+t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +z: U32) ->
    {dense(attempt(t, w, r, ep, h, a, b, k, z, B.at(t, b))) == F.attempt(True{}, B.expand(t), w, r, ep, h, a, b, k, z) : E.Rows}:
  +row = play(t, w, r, h, a, b, z, k, B.at(t, b))
  +geom = geometry(t, r, w, ep, a, b, z, k)
  %geometry_exact(t, r, w, ep, a, b, z, k) : {dense(attempt(t, w, r, ep, h, a, b, k, z, B.at(t, b))) == F.guarded(_, u => F.checked(w, C.result(B.expand(t), w, r, h, a, b, z, k))) : E.Rows}
  %played(t, w, r, h, a, b, z, k) : {dense(attempt(t, w, r, ep, h, a, b, k, z, B.at(t, b))) == F.guarded(geom, u => F.checked(w, _)) : E.Rows}
  guard_exact(geom, u => safe(row, w), u => F.checked(w, result(row)), safe_exact(row, w))

def codes(n: Nat, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +dest: C.Cell) -> Rows:
  match n:
    case 0n: []
    case 1n++i: append(attempt(t, w, r, ep, h, a, b, k, U32.from_nat(i), dest), codes(i, t, w, r, ep, h, a, b, k, dest))

def codes_exact(+n: Nat, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan) ->
    {dense(codes(n, t, w, r, ep, h, a, b, k, B.at(t, b))) == F.alternatives(True{}, B.expand(t), w, r, ep, h, a, b, k, n) : E.Rows}:
  match n:
    case 0n: {==}
    case 1n++i:
      +q = attempt(t, w, r, ep, h, a, b, k, U32.from_nat(i), B.at(t, b))
      +rest = codes(i, t, w, r, ep, h, a, b, k, B.at(t, b))
      %Equal.sym(E.Rows, dense(append(q, rest)), E.append(dense(q), dense(rest)), appended(q, rest)) : {_ == F.alternatives(True{}, B.expand(t), w, r, ep, h, a, b, k, n) : E.Rows}
      F.join(dense(q), F.attempt(True{}, B.expand(t), w, r, ep, h, a, b, k, U32.from_nat(i)), dense(rest), F.alternatives(True{}, B.expand(t), w, r, ep, h, a, b, k, i), attempt_exact(t, w, r, ep, h, a, b, k, U32.from_nat(i)), codes_exact(i, t, w, r, ep, h, a, b, k))

def target(on: Bool, t: B.Board, w: Bool, r: U32, ep: U32, h: Nat, a: U32, b: U32, k: C.KindOfMan, dest: C.Cell) -> Rows:
  match on k:
    case False{} _: []
    case True{} C.Pawn{}: codes(5n, t, w, r, ep, h, a, b, C.Pawn{}, dest)
    case True{} _: codes(1n, t, w, r, ep, h, a, b, k, dest)

def target_exact(+on: Bool, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan) ->
    {dense(target(on, t, w, r, ep, h, a, b, k, B.at(t, b))) == F.options(on, B.expand(t), w, r, ep, h, a, b, k) : E.Rows}:
  match on k:
    case False{} _: {==}
    case True{} C.Pawn{}: codes_exact(5n, t, w, r, ep, h, a, b, C.Pawn{})
    case True{} C.Queen{}: codes_exact(1n, t, w, r, ep, h, a, b, C.Queen{})
    case True{} C.Rook{}: codes_exact(1n, t, w, r, ep, h, a, b, C.Rook{})
    case True{} C.Bishop{}: codes_exact(1n, t, w, r, ep, h, a, b, C.Bishop{})
    case True{} C.Knight{}: codes_exact(1n, t, w, r, ep, h, a, b, C.Knight{})
    case True{} C.King{}: codes_exact(1n, t, w, r, ep, h, a, b, C.King{})

def dests(n: Nat, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +color: Bool, +k: C.KindOfMan) -> Rows:
  match n:
    case 0n: []
    case 1n++i:
      +b = U32.from_nat(i)
      +dest = B.at(t, b)
      on = (U32.is_lt(a, 64) && U32.is_lt(b, 64)) && (Bool.not(Bool.xor(w, color)) && C.target_ok(w, dest))
      append(target(on, t, w, r, ep, h, a, b, k, dest), dests(i, t, w, r, ep, h, a, color, k))

def dests_exact(+n: Nat, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +color: Bool, +k: C.KindOfMan) ->
    {dense(dests(n, t, w, r, ep, h, a, color, k)) == F.dests(U32.is_lt(a, 64), B.expand(t), w, r, ep, h, a, C.Man{color, k}, n) : E.Rows}:
  match n:
    case 0n: {==}
    case 1n++i:
      +b = U32.from_nat(i)
      +dest = B.at(t, b)
      +on = (U32.is_lt(a, 64) && U32.is_lt(b, 64)) && (Bool.not(Bool.xor(w, color)) && C.target_ok(w, dest))
      +q = target(on, t, w, r, ep, h, a, b, k, dest)
      +rest = dests(i, t, w, r, ep, h, a, color, k)
      +tail = F.dests(U32.is_lt(a, 64), B.expand(t), w, r, ep, h, a, C.Man{color, k}, i)
      %B.at_exact(t, b) : {dense(append(q, rest)) == E.append(F.options((U32.is_lt(a, 64) && U32.is_lt(b, 64)) && (Bool.not(Bool.xor(w, color)) && C.target_ok(w, _)), B.expand(t), w, r, ep, h, a, b, k), tail) : E.Rows}
      %Equal.sym(E.Rows, dense(append(q, rest)), E.append(dense(q), dense(rest)), appended(q, rest)) : {_ == E.append(F.options(on, B.expand(t), w, r, ep, h, a, b, k), tail) : E.Rows}
      F.join(dense(q), F.options(on, B.expand(t), w, r, ep, h, a, b, k), dense(rest), tail, target_exact(on, t, w, r, ep, h, a, b, k), dests_exact(i, t, w, r, ep, h, a, color, k))

# Only inspect board contents for geometrically possible destinations.
# The filter includes double pushes, diagonal captures and castling.
def shape(w: Bool, r: U32, a: U32, b: U32, k: C.KindOfMan) -> Bool:
  Targets.shape(Targets.rule(w, r, k), a, b)

def no_pawn(+straight: Bool, +step: Bool, +double: Bool, +capture: Bool, +empty: Bool, +t: B.Board, +a: U32, +b: U32, +can_take: Bool,
    no: {straight && (step || double) || capture == False{} : Bool}) ->
    {(straight && empty && (step || Safety.line(double, t, a, b))) || (capture && can_take) == False{} : Bool}:
  match straight step double:
    case False{} _ _:
      %Equal.sym(Bool, capture, False{}, no) : {(_ && can_take) == False{} : Bool}
      {==}
    case True{} False{} False{}:
      %Equal.sym(Bool, capture, False{}, no) : {(empty && False{}) || (_ && can_take) == False{} : Bool}
      %Equal.sym(Bool, empty && False{}, False{}, Move.and_false(empty)) : {_ || False{} == False{} : Bool}
      {==}
    case True{} True{} _: Empty.absurd({(empty && True{}) || (capture && can_take) == False{} : Bool}, Move.absurd_bool(Equal.sym(Bool, True{}, False{}, no)))
    case True{} False{} True{}: Empty.absurd({(empty && Safety.line(True{}, t, a, b)) || (capture && can_take) == False{} : Bool}, Move.absurd_bool(Equal.sym(Bool, True{}, False{}, no)))

def no_push(+on: Bool, +t: B.Board, +w: Bool, +ep: U32, +a: U32, +b: U32,
    no: {shape(w, 0, a, b, C.Pawn{}) == False{} : Bool}) -> {pawn(on, t, w, ep, a, b) == False{} : Bool}:
  match on:
    case False{}: {==}
    case True{}:
      +e = C.vacant(B.at(t, b))
      +double = U32.is_eq(C.rank(a), C.choose(w, 1, 6)) && C.advance(w, a, b, 2)
      +take = Bool.not(e) || (U32.is_eq(b, ep) && U32.is_eq(C.rank(a), C.choose(w, 4, 3)) && C.owns(~C.is_pawn, Bool.not(w), B.at(t, C.beside(a, b))))
      no_pawn(U32.is_eq(C.file(a), C.file(b)), C.advance(w, a, b, 1), double, A.attack([], w, C.Pawn{}, a, b), e, t, a, b, take, no)

def no_king(+step: Bool, +path: Bool, +t: B.Board, +r: U32, +w: Bool, +a: U32, +b: U32,
    no: {step || path == False{} : Bool}) -> {step || castle(path, t, r, w, a, b) == False{} : Bool}:
  match step:
    case True{}: no
    case False{}:
      %Equal.sym(Bool, path, False{}, no) : {castle(_, t, r, w, a, b) == False{} : Bool}
      {==}

def impossible(+t: B.Board, +w: Bool, +r: U32, +ep: U32, +a: U32, +b: U32, +z: U32, +k: C.KindOfMan,
    no: {shape(w, r, a, b, k) == False{} : Bool}) -> {geometry(t, r, w, ep, a, b, z, k) == False{} : Bool}:
  match k:
    case C.Pawn{}: no_push(Dense.promotion(w, b, z), t, w, ep, a, b, no)
    case C.King{}:
      +v = A.attack([], w, C.King{}, a, b)
      +path = Dense.home_path(w, a, b, r)
      %Equal.sym(Bool, v || castle(path, t, r, w, a, b), False{}, no_king(v, path, t, r, w, a, b, no)) : {U32.is_eq(z, 0) && _ == False{} : Bool}
      Move.and_false(U32.is_eq(z, 0))
    case C.Knight{}:
      %Equal.sym(Bool, shape(w, r, a, b, k), False{}, no) : {U32.is_eq(z, 0) && _ == False{} : Bool}
      Move.and_false(U32.is_eq(z, 0))
    case C.Bishop{}:
      %Equal.sym(Bool, Dense.diagonal(a, b), False{}, no) : {U32.is_eq(z, 0) && Safety.line(_, t, a, b) == False{} : Bool}
      Move.and_false(U32.is_eq(z, 0))
    case C.Rook{}:
      %Equal.sym(Bool, Dense.straight(a, b), False{}, no) : {U32.is_eq(z, 0) && Safety.line(_, t, a, b) == False{} : Bool}
      Move.and_false(U32.is_eq(z, 0))
    case C.Queen{}:
      %Equal.sym(Bool, Dense.queen_line(a, b), False{}, no) : {U32.is_eq(z, 0) && Safety.line(_, t, a, b) == False{} : Bool}
      Move.and_false(U32.is_eq(z, 0))

def no_codes(+n: Nat, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +dest: C.Cell,
    +no: {shape(w, r, a, b, k) == False{} : Bool}) -> {codes(n, t, w, r, ep, h, a, b, k, dest) == [] : Rows}:
  match n:
    case 0n: {==}
    case 1n++i:
      +z = U32.from_nat(i)
      %Equal.sym(Bool, geometry(t, r, w, ep, a, b, z, k), False{}, impossible(t, w, r, ep, a, b, z, k, no)) :
        {append(guard(_, u => safe(play(t, w, r, h, a, b, z, k, dest), w)), codes(i, t, w, r, ep, h, a, b, k, dest)) == [] : Rows}
      no_codes(i, t, w, r, ep, h, a, b, k, dest, no)

def no_target(+on: Bool, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +dest: C.Cell,
    no: {shape(w, r, a, b, k) == False{} : Bool}) -> {target(on, t, w, r, ep, h, a, b, k, dest) == [] : Rows}:
  match on k:
    case False{} _: {==}
    case True{} C.Pawn{}: no_codes(5n, t, w, r, ep, h, a, b, k, dest, no)
    case True{} C.King{}: no_codes(1n, t, w, r, ep, h, a, b, k, dest, no)
    case True{} C.Queen{}: no_codes(1n, t, w, r, ep, h, a, b, k, dest, no)
    case True{} C.Rook{}: no_codes(1n, t, w, r, ep, h, a, b, k, dest, no)
    case True{} C.Bishop{}: no_codes(1n, t, w, r, ep, h, a, b, k, dest, no)
    case True{} C.Knight{}: no_codes(1n, t, w, r, ep, h, a, b, k, dest, no)

# Accumulate in ascending square order, then prepend each legal move to
# recover exactly the descending order used by the move specification.
def candidates(n: Nat, w: Bool, r: U32, a: U32, k: C.KindOfMan, acc: Targets.Squares) -> Targets.Squares:
  Targets.candidates(n, Targets.rule(w, r, k), a, acc)

def own(n: Nat, on: Bool, t: B.Board, +w: Bool, +r: U32, ep: U32, h: Nat, +a: U32, color: Bool, +k: C.KindOfMan, tail: Rows) -> Rows:
  match on:
    case False{}: tail
    case True{}: append(dests(n, t, w, r, ep, h, a, color, k), tail)

def own_exact(+n: Nat, +on: Bool, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +color: Bool, +k: C.KindOfMan, +tail: Rows) ->
    {dense(own(n, on, t, w, r, ep, h, a, color, k, tail)) == E.append(F.own_source(n, on, B.expand(t), w, r, ep, h, a, color, k), dense(tail)) : E.Rows}:
  match on:
    case False{}: {==}
    case True{}:
      +q = dests(n, t, w, r, ep, h, a, color, k)
      %dests_exact(n, t, w, r, ep, h, a, color, k) : {dense(append(q, tail)) == E.append(_, dense(tail)) : E.Rows}
      appended(q, tail)

def from_men(xs: S.Men, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat) -> Rows:
  match xs:
    case Nil{}: []
    case S.Man{a, +color, k} <> rest:
      own(64n, Bool.not(Bool.xor(w, color)), t, w, r, ep, h, a, color, k, from_men(rest, t, w, r, ep, h))

def from_exact(+xs: S.Men, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat) ->
    {dense(from_men(xs, t, w, r, ep, h)) == F.from_men(xs, B.expand(t), w, r, ep, h) : E.Rows}:
  match xs:
    case Nil{}: {==}
    case S.Man{+a, +color, +k} <> +rest:
      +on = Bool.not(Bool.xor(w, color))
      %from_exact(rest, t, w, r, ep, h) : {dense(from_men(xs, t, w, r, ep, h)) == E.append(F.own_source(64n, on, B.expand(t), w, r, ep, h, a, color, k), _) : E.Rows}
      own_exact(64n, on, t, w, r, ep, h, a, color, k, from_men(rest, t, w, r, ep, h))

def rows(p: Position) -> Rows:
  match p:
    case Pos{+t, w, r, ep, h}:
      from_men(B.men(t), t, w, r, ep, h)

def rows_exact(+p: Position) -> {dense(rows(p)) == F.all_moves(expand(p)) : E.Rows}:
  match p:
    case Pos{+t, +w, +r, +ep, +h}:
      %B.scanned(t, 64n, 0, []) : {dense(rows(p)) == F.from_men(_, B.expand(t), w, r, ep, h) : E.Rows}
      from_exact(B.men(t), t, w, r, ep, h)

# Accumulate each legal move directly into its consumer. The proof compares
# this loop with the same fold over the reference list, in the same order.
def fold(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, +ctx: X, rows: Rows, acc: Y) -> Y:
  match rows:
    case Nil{}: acc
    case row <> rest: step(ctx, row, fold(~X, ~Y, ~step, ctx, rest, acc))

def keep(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, +ctx: X, ok: Bool, row: Row, acc: Y) -> Y:
  match ok:
    case True{}: step(ctx, row, acc)
    case False{}: acc

def include(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, +ctx: X, +row: Row, w: Bool, acc: Y) -> Y:
  match row:
    case Played{_, Child{t, _, _, _, _}, _}: keep(~X, ~Y, ~step, ctx, Check.safe(t, w), row, acc)

def include_if(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, +ctx: X, +ok: Bool, +row: Row, +acc: Y) ->
    {keep(~X, ~Y, ~step, ctx, ok, row, acc) == fold(~X, ~Y, ~step, ctx, guard(ok, u => [row]), acc) : Y}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def included(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, +ctx: X, +row: Row, +w: Bool, +acc: Y) -> {include(~X, ~Y, ~step, ctx, row, w, acc) == fold(~X, ~Y, ~step, ctx, safe(row, w), acc) : Y}:
  match row:
    case Played{_, Child{+t, _, _, _, _}, _}: include_if(~X, ~Y, ~step, ctx, Check.safe(t, w), row, acc)

def emit(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, +ctx: X, start: H.Cleared, on: Bool, +w: Bool, r: U32, h: Nat, a: U32, b: U32, z: U32, k: C.KindOfMan, dest: C.Cell, acc: Y) -> Y:
  match on:
    case False{}: acc
    case True{}: include(~X, ~Y, ~step, ctx, make(start, w, r, h, a, b, z, k, dest), w, acc)

def emitted(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, +ctx: X, +on: Bool, +t: B.Board, +w: Bool, +r: U32, +h: Nat, +a: U32, +b: U32, +z: U32, +k: C.KindOfMan, +dest: C.Cell, +acc: Y) ->
    {emit(~X, ~Y, ~step, ctx, H.lift(t, a), on, w, r, h, a, b, z, k, dest, acc) == fold(~X, ~Y, ~step, ctx, guard(on, u => safe(play(t, w, r, h, a, b, z, k, dest), w)), acc) : Y}:
  match on:
    case False{}: {==}
    case True{}: included(~X, ~Y, ~step, ctx, play(t, w, r, h, a, b, z, k, dest), w, acc)

def push(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, +ctx: X, start: H.Cleared, +t: B.Board, +w: Bool, +r: U32, ep: U32, h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +z: U32, dest: C.Cell, acc: Y) -> Y:
  emit(~X, ~Y, ~step, ctx, start, geometry(t, r, w, ep, a, b, z, k), w, r, h, a, b, z, k, dest, acc)

# A legal pawn move has one ordinary landing or four promotions, never
# both. Check the board once and preserve the order of the reference fold.
def endings(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, +ctx: X, +start: H.Cleared, last: Bool, +ok: Bool, +w: Bool, +r: U32, +h: Nat, +a: U32, +b: U32, +dest: C.Cell, acc: Y) -> Y:
  match last:
    case False{}:
      emit(~X, ~Y, ~step, ctx, start, ok, w, r, h, a, b, 0, C.Pawn{}, dest, acc)
    case True{}:
      n = emit(~X, ~Y, ~step, ctx, start, ok, w, r, h, a, b, 1, C.Pawn{}, dest, acc)
      d = emit(~X, ~Y, ~step, ctx, start, ok, w, r, h, a, b, 2, C.Pawn{}, dest, n)
      x = emit(~X, ~Y, ~step, ctx, start, ok, w, r, h, a, b, 3, C.Pawn{}, dest, d)
      emit(~X, ~Y, ~step, ctx, start, ok, w, r, h, a, b, 4, C.Pawn{}, dest, x)

def landings(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, +ctx: X, +start: H.Cleared, last: Bool, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +dest: C.Cell, acc: Y) -> Y:
  endings(~X,~Y,~step,ctx,start,last,pawn_step(t,w,ep,a,b),w,r,h,a,b,dest,acc)

def offer(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, +ctx: X, start: H.Cleared, on: Bool, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +dest: C.Cell, acc: Y) -> Y:
  match on k:
    case False{} _: acc
    case True{} C.Pawn{}: landings(~X, ~Y, ~step, ctx, start, U32.is_eq(C.rank(b), C.choose(w, 7, 0)), t, w, r, ep, h, a, b, dest, acc)
    case True{} _: push(~X, ~Y, ~step, ctx, start, t, w, r, ep, h, a, b, k, 0, dest, acc)

def extend(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, +ctx: X, n: Nat, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +dest: C.Cell, acc: Y) -> Y:
  match n:
    case 0n: acc
    case 1n++i: push(~X, ~Y, ~step, ctx, H.lift(t, a), t, w, r, ep, h, a, b, k, U32.from_nat(i), dest, extend(~X, ~Y, ~step, ctx, i, t, w, r, ep, h, a, b, k, dest, acc))

def assoc(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, +ctx: X, +x: Rows, +y: Rows, +z: Y) -> {fold(~X, ~Y, ~step, ctx, x, fold(~X, ~Y, ~step, ctx, y, z)) == fold(~X, ~Y, ~step, ctx, append(x, y), z) : Y}:
  match x:
    case Nil{}: {==}
    case +r <> +t: Equal.cong(Y, Y, v => step(ctx, r, v), fold(~X, ~Y, ~step, ctx, t, fold(~X, ~Y, ~step, ctx, y, z)), fold(~X, ~Y, ~step, ctx, append(t, y), z), assoc(~X, ~Y, ~step, ctx, t, y, z))

def extended(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, +ctx: X, +n: Nat, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +dest: C.Cell, +acc: Y) ->
    {extend(~X, ~Y, ~step, ctx, n, t, w, r, ep, h, a, b, k, dest, acc) == fold(~X, ~Y, ~step, ctx, codes(n, t, w, r, ep, h, a, b, k, dest), acc) : Y}:
  match n:
    case 0n: {==}
    case 1n++i:
      +z = U32.from_nat(i)
      +on = geometry(t, r, w, ep, a, b, z, k)
      +head = attempt(t, w, r, ep, h, a, b, k, z, dest)
      +rest = codes(i, t, w, r, ep, h, a, b, k, dest)
      +v = extend(~X, ~Y, ~step, ctx, i, t, w, r, ep, h, a, b, k, dest, acc)
      %assoc(~X, ~Y, ~step, ctx, head, rest, acc) : {push(~X, ~Y, ~step, ctx, H.lift(t, a), t, w, r, ep, h, a, b, k, z, dest, v) == _ : Y}
      %extended(~X, ~Y, ~step, ctx, i, t, w, r, ep, h, a, b, k, dest, acc) : {push(~X, ~Y, ~step, ctx, H.lift(t, a), t, w, r, ep, h, a, b, k, z, dest, v) == fold(~X, ~Y, ~step, ctx, head, _) : Y}
      emitted(~X, ~Y, ~step, ctx, on, t, w, r, h, a, b, z, k, dest, v)

def pawn_codes(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, +ctx: X, +last: Bool, n: Nat, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +dest: C.Cell, acc: Y) -> Y:
  match n:
    case 0n: acc
    case 1n++i:
      +z = U32.from_nat(i)
      ok = pawn(Bool.not(Bool.xor(last, U32.is_ne(z, 0))) && U32.is_le(z, 4), t, w, ep, a, b)
      emit(~X, ~Y, ~step, ctx, H.lift(t, a), ok, w, r, h, a, b, z, C.Pawn{}, dest,
        pawn_codes(~X, ~Y, ~step, ctx, last, i, t, w, r, ep, h, a, b, dest, acc))

def landings_exact(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, +ctx: X, +last: Bool, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +dest: C.Cell, +acc: Y) ->
    {landings(~X, ~Y, ~step, ctx, H.lift(t, a), last, t, w, r, ep, h, a, b, dest, acc) ==
     pawn_codes(~X, ~Y, ~step, ctx, last, 5n, t, w, r, ep, h, a, b, dest, acc) : Y}:
  match last:
    case True{}: {==}
    case False{}: {==}

def offered(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, +ctx: X, +on: Bool, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +dest: C.Cell, +acc: Y) ->
    {offer(~X, ~Y, ~step, ctx, H.lift(t, a), on, t, w, r, ep, h, a, b, k, dest, acc) == fold(~X, ~Y, ~step, ctx, target(on, t, w, r, ep, h, a, b, k, dest), acc) : Y}:
  match on k:
    case False{} _: {==}
    case True{} C.Pawn{}:
      +last = U32.is_eq(C.rank(b), C.choose(w, 7, 0))
      Equal.trans(Y, landings(~X, ~Y, ~step, ctx, H.lift(t, a), last, t, w, r, ep, h, a, b, dest, acc),
        pawn_codes(~X, ~Y, ~step, ctx, last, 5n, t, w, r, ep, h, a, b, dest, acc),
        fold(~X, ~Y, ~step, ctx, target(True{}, t, w, r, ep, h, a, b, k, dest), acc),
        landings_exact(~X, ~Y, ~step, ctx, last, t, w, r, ep, h, a, b, dest, acc),
        extended(~X, ~Y, ~step, ctx, 5n, t, w, r, ep, h, a, b, k, dest, acc))
    case True{} C.King{}: extended(~X, ~Y, ~step, ctx, 1n, t, w, r, ep, h, a, b, k, dest, acc)
    case True{} C.Queen{}: extended(~X, ~Y, ~step, ctx, 1n, t, w, r, ep, h, a, b, k, dest, acc)
    case True{} C.Rook{}: extended(~X, ~Y, ~step, ctx, 1n, t, w, r, ep, h, a, b, k, dest, acc)
    case True{} C.Bishop{}: extended(~X, ~Y, ~step, ctx, 1n, t, w, r, ep, h, a, b, k, dest, acc)
    case True{} C.Knight{}: extended(~X, ~Y, ~step, ctx, 1n, t, w, r, ep, h, a, b, k, dest, acc)

# A quiet move that is already known to be legal can be consumed
# before materializing its child. The consumer must agree with the
# ordinary row fold for every landing, including captures.
def rights(r: U32, removed: U32, a: U32, b: U32) -> U32:
  U32.and(r,U32.not((removed .|. C.rook_bit(a) .|. C.rook_bit(b) : U32)))

# Nearly every position in a material class has no rights. In that case
# neither endpoint needs a rook-square lookup.
def remaining(empty: Bool, r: U32, mask: U32, a: U32, b: U32) -> U32:
  match empty:
    case True{}: 0
    case False{}: rights(r,mask,a,b)

def remaining_exact(+empty: Bool, +r: U32, +mask: U32, +a: U32, +b: U32,
    eq: {U32.is_eq(r,0) == empty : Bool}) ->
    {remaining(empty,r,mask,a,b) == rights(r,mask,a,b) : U32}:
  match empty:
    case False{}: {==}
    case True{}:
      +v = U32.not((mask .|. C.rook_bit(a) .|. C.rook_bit(b) : U32))
      %Equal.sym(U32,r,0,Squares.eq_u32(r,0,eq)) : {0 == U32.and(_,v) : U32}
      Equal.sym(U32,U32.and(0,v),0,Bits.masked_zero(v))

def landing(start: H.Cleared, +w: Bool, r: U32, h: Nat, a: U32, +b: U32, k: C.KindOfMan, dest: C.Cell) -> Row:
  +zero = Bool.not(C.vacant(dest))
  pos = H.land(start,b,C.Man{w,k})
  Played{C.Step{a,b,0},Child{pos,Bool.not(w),r,64,C.next_clock(h,zero)},zero}

def Land(-X: Data, -Y: Data) -> Type:
  X -> H.Cleared -> Bool -> U32 -> Nat -> U32 -> U32 -> C.KindOfMan -> C.Cell -> Y -> Y

def Agrees(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, ~land: Land(X,Y)) -> Type:
  @+x:X -> @+start:H.Cleared -> @+w:Bool -> @+r:U32 -> @+h:Nat -> @+a:U32 -> @+b:U32 -> @+k:C.KindOfMan -> @+d:C.Cell -> @+t:Y ->
    {land(x,start,w,r,h,a,b,k,d,t) == step(x,landing(start,w,r,h,a,b,k,d),t) : Y}

def normal(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, x: X, start: H.Cleared, w: Bool, r: U32, h: Nat, a: U32, b: U32, k: C.KindOfMan, d: C.Cell, t: Y) -> Y:
  step(x,landing(start,w,r,h,a,b,k,d),t)

def by_row(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y) -> Agrees(~X,~Y,~step,~normal(~X,~Y,~step)):
  +x => +start => +w => +r => +h => +a => +b => +k => +d => +t => {==}

# With the source vacated a non-king officer cannot expose a new
# attacker by landing. Test that condition once per moving officer.
def officer(start: H.Cleared, +w: Bool, r: U32, h: Nat, +a: U32, +b: U32, k: C.KindOfMan, dest: C.Cell) -> Row:
  +zero = Bool.not(C.vacant(dest))
  lost = (0 .|. C.rook_bit(a) .|. C.rook_bit(b) : U32)
  pos = H.land(start, b, C.Man{w, k})
  Played{C.Step{a, b, 0}, Child{pos, Bool.not(w), U32.and(r, U32.not(lost)), 64, C.next_clock(h, zero)}, zero}

# The destination list has already checked the piece's geometry.
def path(t: B.Board, k: C.KindOfMan, a: U32, b: U32, ray: Maybe<&2, M.Mask>, o: M.Occupancy) -> Bool:
  match k:
    case C.Knight{}: True{}
    case _: M.free(t, a, b, ray, o)

def direct(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, ~land: Land(X,Y), ctx: X, start: H.Cleared, on: Bool, w: Bool, +r: U32, h: Nat, +a: U32, +b: U32, k: C.KindOfMan, dest: C.Cell, acc: Y) -> Y:
  match on:
    case False{}: acc
    case True{}: land(ctx,start,w,remaining(U32.is_eq(r,0),r,0,a,b),h,a,b,k,dest,acc)

def direct_exact(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, ~land: Land(X,Y), ~agrees: Agrees(~X,~Y,~step,~land), +ctx: X, +start: H.Cleared, +on: Bool, +w: Bool, +r: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +dest: C.Cell, +acc: Y,
                 eq: {officer(start, w, r, h, a, b, k, dest) == make(start, w, r, h, a, b, 0, k, dest) : Row},
                 ok: {Check.safe(place(start, w, k, a, b, 0, dest), w) == True{} : Bool}) ->
    {direct(~X, ~Y, ~step, ~land, ctx, start, on, w, r, h, a, b, k, dest, acc) == emit(~X, ~Y, ~step, ctx, start, on, w, r, h, a, b, 0, k, dest, acc) : Y}:
  match on:
    case False{}: {==}
    case True{}:
      +row = make(start, w, r, h, a, b, 0, k, dest)
      %Equal.sym(U32,remaining(U32.is_eq(r,0),r,0,a,b),rights(r,0,a,b),remaining_exact(U32.is_eq(r,0),r,0,a,b,{==})) :
        {land(ctx,start,w,_,h,a,b,k,dest,acc) == include(~X, ~Y, ~step, ctx, row, w, acc) : Y}
      %Equal.sym(Y,land(ctx,start,w,rights(r,0,a,b),h,a,b,k,dest,acc),step(ctx,officer(start,w,r,h,a,b,k,dest),acc),
        agrees(ctx,start,w,rights(r,0,a,b),h,a,b,k,dest,acc)) :
        {_ == include(~X, ~Y, ~step, ctx, row, w, acc) : Y}
      %Equal.sym(Row, officer(start, w, r, h, a, b, k, dest), row, eq) : {step(ctx, _, acc) == include(~X, ~Y, ~step, ctx, row, w, acc) : Y}
      %ok : {keep(~X, ~Y, ~step, ctx, _, row, acc) == include(~X, ~Y, ~step, ctx, row, w, acc) : Y}
      {==}

# The destination table has established a king step or a potential
# castle. Once the two-file case is excluded only the step remains.
def no_castle(+w: Bool, +r: U32, +a: U32, +b: U32, normal: {U32.is_eq(C.delta(C.file(a), C.file(b)), 2) == False{} : Bool}) ->
    {Dense.home_path(w, a, b, r) == False{} : Bool}:
  +home = U32.is_eq(a, C.choose(w, 4, 60)) && U32.is_eq(C.rank(a), C.rank(b))
  +allowed = C.has_right(r, C.castle_rook(a, b))
  %Equal.sym(Bool, U32.is_eq(C.delta(C.file(a), C.file(b)), 2), False{}, normal) : {home && _ && allowed == False{} : Bool}
  %Equal.sym(Bool, home && False{}, False{}, Move.and_false(home)) : {_ && allowed == False{} : Bool}
  {==}

def ordinary(+t: B.Board, +w: Bool, +r: U32, +ep: U32, +a: U32, +b: U32,
             normal: {U32.is_eq(C.delta(C.file(a), C.file(b)), 2) == False{} : Bool}) ->
    {geometry(t, r, w, ep, a, b, 0, C.King{}) == shape(w, r, a, b, C.King{}) : Bool}:
  +attack = A.attack([], w, C.King{}, a, b)
  %Equal.sym(Bool, Dense.home_path(w, a, b, r), False{}, no_castle(w, r, a, b, normal)) :
    {attack || castle(_, t, r, w, a, b) == attack || _ : Bool}
  {==}

def royal(start: H.Cleared, +w: Bool, r: U32, h: Nat, +a: U32, +b: U32, dest: C.Cell) -> Row:
  +zero = Bool.not(C.vacant(dest))
  lost = (C.choose(w, 3, 12) .|. C.rook_bit(a) .|. C.rook_bit(b) : U32)
  pos = H.land(start, b, C.Man{w, C.King{}})
  Played{C.Step{a, b, 0}, Child{pos, Bool.not(w), U32.and(r, U32.not(lost)), 64, C.next_clock(h, zero)}, zero}

def royal_exact(+start: H.Cleared, +w: Bool, +r: U32, +h: Nat, +a: U32, +b: U32, +dest: C.Cell,
                normal: {U32.is_eq(C.delta(C.file(a), C.file(b)), 2) == False{} : Bool}) ->
    {royal(start, w, r, h, a, b, dest) == make(start, w, r, h, a, b, 0, C.King{}, dest) : Row}:
  +zero = Bool.not(C.vacant(dest))
  +lost = (C.choose(w, 3, 12) .|. C.rook_bit(a) .|. C.rook_bit(b) : U32)
  +pos = H.land(start, b, C.Man{w, C.King{}})
  %Equal.sym(Bool, U32.is_eq(C.delta(C.file(a), C.file(b)), 2), False{}, normal) :
    {royal(start, w, r, h, a, b, dest) == Played{C.Step{a, b, 0}, Child{special(pos, w, a, b, _, False{}), Bool.not(w), U32.and(r, U32.not(lost)), 64, C.next_clock(h, zero)}, zero} : Row}
  {==}

# The attack summary overestimates enemy reach. Only possible attacks
# need a second look at the position with the moving king in place.
def try_step(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, ~land: Land(X,Y), ctx: X, quick: Bool, start: H.Cleared, +w: Bool, +r: U32, h: Nat, +a: U32, +b: U32, dest: C.Cell, acc: Y) -> Y:
  match quick:
    case True{}: land(ctx,start,w,remaining(U32.is_eq(r,0),r,C.choose(w,3,12),a,b),h,a,b,C.King{},dest,acc)
    case False{}: include(~X, ~Y, ~step, ctx, royal(start,w,r,h,a,b,dest), w, acc)

def march(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, ~land: Land(X,Y), ctx: X, start: H.Cleared, wide: Bool, quick: Bool, t: B.Board, +w: Bool, +r: U32, ep: U32, h: Nat, +a: U32, +b: U32, dest: C.Cell, acc: Y) -> Y:
  match wide:
    case True{}: emit(~X, ~Y, ~step, ctx, start, geometry(t, r, w, ep, a, b, 0, C.King{}), w, r, h, a, b, 0, C.King{}, dest, acc)
    case False{}: try_step(~X, ~Y, ~step, ~land, ctx, quick, start,w,r,h,a,b,dest,acc)

def guarded(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, ~land: Land(X,Y), ~agrees: Agrees(~X,~Y,~step,~land), +ctx: X, +start: H.Cleared, +quick: Bool, +w: Bool, +r: U32, +h: Nat, +a: U32, +b: U32, +dest: C.Cell, +acc: Y,
    +can: {Threats.clear(Threats.prepare(start, w, C.King{}), w, b) == quick : Bool}) ->
    {try_step(~X, ~Y, ~step, ~land, ctx, quick, start,w,r,h,a,b,dest,acc) ==
     include(~X, ~Y, ~step, ctx, royal(start, w, r, h, a, b, dest), w, acc) : Y}:
  match quick:
    case False{}: {==}
    case True{}:
      +row = royal(start, w, r, h, a, b, dest)
      +free = Threats.cleared(start, w, b, can)
      +mask = rights(r,C.choose(w,3,12),a,b)
      +removed = C.choose(w,3,12)
      %Equal.sym(U32,remaining(U32.is_eq(r,0),r,removed,a,b),mask,remaining_exact(U32.is_eq(r,0),r,removed,a,b,{==})) :
        {land(ctx,start,w,_,h,a,b,C.King{},dest,acc) == include(~X, ~Y, ~step, ctx, row, w, acc) : Y}
      %Equal.sym(Y,land(ctx,start,w,mask,h,a,b,C.King{},dest,acc),step(ctx,row,acc),agrees(ctx,start,w,mask,h,a,b,C.King{},dest,acc)) :
        {_ == include(~X, ~Y, ~step, ctx, row, w, acc) : Y}
      %Pin.king(start, w, b, Threats.sole(start, w, b, can), free) :
        {keep(~X, ~Y, ~step, ctx, _, row, acc) == include(~X, ~Y, ~step, ctx, row, w, acc) : Y}
      {==}

def marched(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, ~land: Land(X,Y), ~agrees: Agrees(~X,~Y,~step,~land), +ctx: X, +start: H.Cleared, +wide: Bool, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +dest: C.Cell, +acc: Y,
    +normal: {U32.is_eq(C.delta(C.file(a), C.file(b)), 2) == wide : Bool}, geom: {shape(w, r, a, b, C.King{}) == True{} : Bool}) ->
    {march(~X, ~Y, ~step, ~land, ctx, start, wide, Threats.clear(Threats.prepare(start, w, C.King{}), w, b), t, w, r, ep, h, a, b, dest, acc) ==
     emit(~X, ~Y, ~step, ctx, start, geometry(t, r, w, ep, a, b, 0, C.King{}), w, r, h, a, b, 0, C.King{}, dest, acc) : Y}:
  match wide:
    case True{}: {==}
    case False{}:
      +row = royal(start, w, r, h, a, b, dest)
      +quick = Threats.clear(Threats.prepare(start, w, C.King{}), w, b)
      +result = try_step(~X, ~Y, ~step, ~land, ctx, quick, start,w,r,h,a,b,dest,acc)
      +legal = geometry(t, r, w, ep, a, b, 0, C.King{})
      %Equal.sym(Bool, legal, True{}, Equal.trans(Bool, legal, shape(w, r, a, b, C.King{}), True{}, ordinary(t, w, r, ep, a, b, normal), geom)) :
        {result == emit(~X, ~Y, ~step, ctx, start, _, w, r, h, a, b, 0, C.King{}, dest, acc) : Y}
      %royal_exact(start, w, r, h, a, b, dest, normal) :
        {result == include(~X, ~Y, ~step, ctx, _, w, acc) : Y}
      guarded(~X, ~Y, ~step, ~land, ~agrees, ctx, start, quick, w, r, h, a, b, dest, acc, {==})

def send(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, ~land: Land(X,Y), ctx: X, +start: H.Cleared, free: Bool, threat: Threats.Threat, ray: Maybe<&2, M.Mask>, o: M.Occupancy, on: Bool, t: B.Board, +w: Bool, +r: U32, ep: U32, h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, dest: C.Cell, acc: Y) -> Y:
  match free on k:
    case False{} _ _: offer(~X, ~Y, ~step, ctx, start, on, t, w, r, ep, h, a, b, k, dest, acc)
    case True{} False{} _: acc
    case True{} True{} C.King{}:
      march(~X, ~Y, ~step, ~land, ctx, start, U32.is_eq(C.delta(C.file(a), C.file(b)), 2), Threats.clear(threat, w, b), t, w, r, ep, h, a, b, dest, acc)
    case True{} True{} _: direct(~X, ~Y, ~step, ~land, ctx, start, path(t, k, a, b, ray, o), w, r, h, a, b, k, dest, acc)

def sent(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, ~land: Land(X,Y), ~agrees: Agrees(~X,~Y,~step,~land), +ctx: X, +start: H.Cleared, +free: Bool, +on: Bool, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +dest: C.Cell, +acc: Y, ok: {Pin.free(start, w, k) == free : Bool},
         geom: {shape(w, r, a, b, k) == True{} : Bool}) ->
    {send(~X, ~Y, ~step, ~land, ctx, start, free, Threats.prepare(start, w, k), Targets.ray(Targets.rule(w, r, k), a, b), M.occupied(t), on, t, w, r, ep, h, a, b, k, dest, acc) == offer(~X, ~Y, ~step, ctx, start, on, t, w, r, ep, h, a, b, k, dest, acc) : Y}:
  match free on k:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} C.Pawn{}: Empty.absurd({send(~X, ~Y, ~step, ~land, ctx, start, free, Threats.prepare(start, w, k), Targets.ray(Targets.rule(w, r, k), a, b), M.occupied(t), on, t, w, r, ep, h, a, b, k, dest, acc) == offer(~X, ~Y, ~step, ctx, start, on, t, w, r, ep, h, a, b, k, dest, acc) : Y}, Move.absurd_bool(ok))
    case True{} True{} C.King{}:
      marched(~X, ~Y, ~step, ~land, ~agrees, ctx, start, U32.is_eq(C.delta(C.file(a), C.file(b)), 2), t, w, r, ep, h, a, b, dest, acc, {==}, geom)
    case True{} True{} C.Queen{}:
      %Equal.sym(Bool, M.free(t, a, b, M.hint(Targets.limit(a), a, b), M.occupied(t)), Safety.line(True{}, t, a, b), M.exact(Targets.limit(a), a, b, t, Targets.limit_exact(a))) :
        {direct(~X, ~Y, ~step, ~land, ctx, start, _, w, r, h, a, b, k, dest, acc) == push(~X, ~Y, ~step, ctx, start, t, w, r, ep, h, a, b, k, 0, dest, acc) : Y}
      %geom : {direct(~X, ~Y, ~step, ~land, ctx, start, Safety.line(_, t, a, b), w, r, h, a, b, k, dest, acc) == push(~X, ~Y, ~step, ctx, start, t, w, r, ep, h, a, b, k, 0, dest, acc) : Y}
      direct_exact(~X, ~Y, ~step, ~land, ~agrees, ctx, start, geometry(t, r, w, ep, a, b, 0, k), w, r, h, a, b, k, dest, acc, {==}, Pin.safe(start, w, k, b, {==}, ok))
    case True{} True{} C.Rook{}:
      %Equal.sym(Bool, M.free(t, a, b, M.hint(Targets.limit(a), a, b), M.occupied(t)), Safety.line(True{}, t, a, b), M.exact(Targets.limit(a), a, b, t, Targets.limit_exact(a))) :
        {direct(~X, ~Y, ~step, ~land, ctx, start, _, w, r, h, a, b, k, dest, acc) == push(~X, ~Y, ~step, ctx, start, t, w, r, ep, h, a, b, k, 0, dest, acc) : Y}
      %geom : {direct(~X, ~Y, ~step, ~land, ctx, start, Safety.line(_, t, a, b), w, r, h, a, b, k, dest, acc) == push(~X, ~Y, ~step, ctx, start, t, w, r, ep, h, a, b, k, 0, dest, acc) : Y}
      direct_exact(~X, ~Y, ~step, ~land, ~agrees, ctx, start, geometry(t, r, w, ep, a, b, 0, k), w, r, h, a, b, k, dest, acc, {==}, Pin.safe(start, w, k, b, {==}, ok))
    case True{} True{} C.Bishop{}:
      %Equal.sym(Bool, M.free(t, a, b, M.hint(Targets.limit(a), a, b), M.occupied(t)), Safety.line(True{}, t, a, b), M.exact(Targets.limit(a), a, b, t, Targets.limit_exact(a))) :
        {direct(~X, ~Y, ~step, ~land, ctx, start, _, w, r, h, a, b, k, dest, acc) == push(~X, ~Y, ~step, ctx, start, t, w, r, ep, h, a, b, k, 0, dest, acc) : Y}
      %geom : {direct(~X, ~Y, ~step, ~land, ctx, start, Safety.line(_, t, a, b), w, r, h, a, b, k, dest, acc) == push(~X, ~Y, ~step, ctx, start, t, w, r, ep, h, a, b, k, 0, dest, acc) : Y}
      direct_exact(~X, ~Y, ~step, ~land, ~agrees, ctx, start, geometry(t, r, w, ep, a, b, 0, k), w, r, h, a, b, k, dest, acc, {==}, Pin.safe(start, w, k, b, {==}, ok))
    case True{} True{} C.Knight{}:
      %geom : {direct(~X, ~Y, ~step, ~land, ctx, start, _, w, r, h, a, b, k, dest, acc) == push(~X, ~Y, ~step, ctx, start, t, w, r, ep, h, a, b, k, 0, dest, acc) : Y}
      direct_exact(~X, ~Y, ~step, ~land, ~agrees, ctx, start, geometry(t, r, w, ep, a, b, 0, k), w, r, h, a, b, k, dest, acc, {==}, Pin.safe(start, w, k, b, {==}, ok))

def walk(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, ~land: Land(X,Y), +ctx: X, +start: H.Cleared, +free: Bool, +threat: Threats.Threat, +o: M.Occupancy, bs: Targets.Squares, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +color: Bool, +k: C.KindOfMan, acc: Y) -> Y:
  match bs:
    case Targets.End{}: acc
    case Targets.Aim{+b, mask, ray, rest}:
      +dest = EmptyTarget.choose(EmptyTarget.masked(mask,b,o),t,b)
      on = (U32.is_lt(a, 64) && U32.is_lt(b, 64)) && (Bool.not(Bool.xor(w, color)) && C.target_ok(w, dest))
      walk(~X, ~Y, ~step, ~land, ctx, start, free, threat, o, rest, t, w, r, ep, h, a, color, k, send(~X, ~Y, ~step, ~land, ctx, start, free, threat, ray, o, on, t, w, r, ep, h, a, b, k, dest, acc))

def visit(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, ~land: Land(X,Y), +ctx: X, o: M.Occupancy, bs: Targets.Squares, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +color: Bool, +k: C.KindOfMan, acc: Y) -> Y:
  +start = H.lift(t, a)
  +free = Pin.free(start, w, k)
  walk(~X, ~Y, ~step, ~land, ctx, start, free, Threats.prepare(start, w, k), o, bs, t, w, r, ep, h, a, color, k, acc)

def visit_step(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, ~land: Land(X,Y), ~agrees: Agrees(~X,~Y,~step,~land), +ctx: X, +bs: Targets.Squares, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +color: Bool, +k: C.KindOfMan, +b: U32, +acc: Y, +keep: Bool,
    eq: {shape(w, r, a, b, k) == keep : Bool}) ->
    {visit(~X, ~Y, ~step, ~land, ctx, M.occupied(t), Targets.prepend(Targets.rule(w, r, k), a, b, bs, keep), t, w, r, ep, h, a, color, k, acc) ==
      visit(~X, ~Y, ~step, ~land, ctx, M.occupied(t), bs, t, w, r, ep, h, a, color, k, fold(~X, ~Y, ~step, ctx, target((U32.is_lt(a, 64) && U32.is_lt(b, 64)) && (Bool.not(Bool.xor(w, color)) && C.target_ok(w, B.at(t, b))), t, w, r, ep, h, a, b, k, B.at(t, b)), acc)) : Y}:
  match keep:
    case True{}:
      +dest = B.at(t, b)
      +on = (U32.is_lt(a, 64) && U32.is_lt(b, 64)) && (Bool.not(Bool.xor(w, color)) && C.target_ok(w, dest))
      +start = H.lift(t, a)
      +free = Pin.free(start, w, k)
      +o = M.occupied(t)
      %Equal.sym(C.Cell, EmptyTarget.read(t, b, o), dest, EmptyTarget.exact(t, b)) :
        {visit(~X, ~Y, ~step, ~land, ctx, M.occupied(t), bs, t, w, r, ep, h, a, color, k,
          send(~X, ~Y, ~step, ~land, ctx, start, free, Threats.prepare(start, w, k), Targets.ray(Targets.rule(w, r, k), a, b), o,
            (U32.is_lt(a, 64) && U32.is_lt(b, 64)) && (Bool.not(Bool.xor(w, color)) && C.target_ok(w, _)), t, w, r, ep, h, a, b, k, _, acc)) ==
         visit(~X, ~Y, ~step, ~land, ctx, M.occupied(t), bs, t, w, r, ep, h, a, color, k, fold(~X, ~Y, ~step, ctx, target(on, t, w, r, ep, h, a, b, k, dest), acc)) : Y}
      %Equal.sym(Y, send(~X, ~Y, ~step, ~land, ctx, start, free, Threats.prepare(start, w, k), Targets.ray(Targets.rule(w, r, k), a, b), M.occupied(t), on, t, w, r, ep, h, a, b, k, dest, acc), offer(~X, ~Y, ~step, ctx, start, on, t, w, r, ep, h, a, b, k, dest, acc),
        sent(~X, ~Y, ~step, ~land, ~agrees, ctx, start, free, on, t, w, r, ep, h, a, b, k, dest, acc, {==}, eq)) :
        {visit(~X, ~Y, ~step, ~land, ctx, M.occupied(t), bs, t, w, r, ep, h, a, color, k, _) ==
         visit(~X, ~Y, ~step, ~land, ctx, M.occupied(t), bs, t, w, r, ep, h, a, color, k, fold(~X, ~Y, ~step, ctx, target(on, t, w, r, ep, h, a, b, k, dest), acc)) : Y}
      Equal.cong(Y, Y, v => visit(~X, ~Y, ~step, ~land, ctx, M.occupied(t), bs, t, w, r, ep, h, a, color, k, v), offer(~X, ~Y, ~step, ctx, H.lift(t, a), on, t, w, r, ep, h, a, b, k, dest, acc),
        fold(~X, ~Y, ~step, ctx, target(on, t, w, r, ep, h, a, b, k, dest), acc), offered(~X, ~Y, ~step, ctx, on, t, w, r, ep, h, a, b, k, dest, acc))
    case False{}:
      +dest = B.at(t, b)
      +on = (U32.is_lt(a, 64) && U32.is_lt(b, 64)) && (Bool.not(Bool.xor(w, color)) && C.target_ok(w, dest))
      %Equal.sym(Rows, target(on, t, w, r, ep, h, a, b, k, dest), [], no_target(on, t, w, r, ep, h, a, b, k, dest, eq)) :
        {visit(~X, ~Y, ~step, ~land, ctx, M.occupied(t), bs, t, w, r, ep, h, a, color, k, acc) == visit(~X, ~Y, ~step, ~land, ctx, M.occupied(t), bs, t, w, r, ep, h, a, color, k, fold(~X, ~Y, ~step, ctx, _, acc)) : Y}
      {==}

def visited(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, ~land: Land(X,Y), ~agrees: Agrees(~X,~Y,~step,~land), +ctx: X, +n: Nat, +w: Bool, +r: U32, +a: U32, +k: C.KindOfMan, +bs: Targets.Squares, +t: B.Board, +ep: U32, +h: Nat, +color: Bool, +tail: Y) ->
    {visit(~X, ~Y, ~step, ~land, ctx, M.occupied(t), candidates(n, w, r, a, k, bs), t, w, r, ep, h, a, color, k, tail) ==
      visit(~X, ~Y, ~step, ~land, ctx, M.occupied(t), bs, t, w, r, ep, h, a, color, k, fold(~X, ~Y, ~step, ctx, dests(n, t, w, r, ep, h, a, color, k), tail)) : Y}:
  match n:
    case 0n: {==}
    case 1n++i:
      +b = U32.from_nat(i)
      +ok = shape(w, r, a, b, k)
      +more = Targets.prepend(Targets.rule(w, r, k), a, b, bs, ok)
      +dest = B.at(t, b)
      +on = (U32.is_lt(a, 64) && U32.is_lt(b, 64)) && (Bool.not(Bool.xor(w, color)) && C.target_ok(w, dest))
      +q = target(on, t, w, r, ep, h, a, b, k, dest)
      +prev = dests(i, t, w, r, ep, h, a, color, k)
      +acc = fold(~X, ~Y, ~step, ctx, prev, tail)
      %assoc(~X, ~Y, ~step, ctx, q, prev, tail) : {visit(~X, ~Y, ~step, ~land, ctx, M.occupied(t), candidates(i, w, r, a, k, more), t, w, r, ep, h, a, color, k, tail) ==
        visit(~X, ~Y, ~step, ~land, ctx, M.occupied(t), bs, t, w, r, ep, h, a, color, k, _) : Y}
      Equal.trans(Y, visit(~X, ~Y, ~step, ~land, ctx, M.occupied(t), candidates(i, w, r, a, k, more), t, w, r, ep, h, a, color, k, tail),
        visit(~X, ~Y, ~step, ~land, ctx, M.occupied(t), more, t, w, r, ep, h, a, color, k, acc), visit(~X, ~Y, ~step, ~land, ctx, M.occupied(t), bs, t, w, r, ep, h, a, color, k, fold(~X, ~Y, ~step, ctx, q, acc)),
        visited(~X, ~Y, ~step, ~land, ~agrees, ctx, i, w, r, a, k, more, t, ep, h, color, tail), visit_step(~X, ~Y, ~step, ~land, ~agrees, ctx, bs, t, w, r, ep, h, a, color, k, b, acc, ok, {==}))

type Input<-X: Data> is Data:
  Source{ctx: X, occupied: M.Occupancy, board: B.Board, w: Bool, r: U32, ep: U32, h: Nat, a: U32, color: Bool, k: C.KindOfMan}

def apply(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, ~land: Land(X,Y), input: Input<X>, bs: Targets.Squares, acc: Y) -> Y:
  match input:
    case Source{ctx, o, t, w, r, ep, h, a, color, k}: visit(~X, ~Y, ~step, ~land, ctx, o, bs, t, w, r, ep, h, a, color, k, acc)

def scan_from(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, ~land: Land(X,Y), +ctx: X, o: M.Occupancy, book: Targets.Table, n: Nat, on: Bool, t: B.Board, +w: Bool, +r: U32, ep: U32, h: Nat, +a: U32, color: Bool, +k: C.KindOfMan, tail: Y) -> Y:
  match on:
    case False{}: tail
    case True{}:
      Targets.seek(~Input<X>, ~Y, ~(x => bs => v => apply(~X, ~Y, ~step, ~land, x, bs, v)), Source{ctx, o, t, w, r, ep, h, a, color, k}, book, n, Targets.rule(w, r, k), a, a, Targets.lane(a), tail)

def scan_exact(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, ~land: Land(X,Y), ~agrees: Agrees(~X,~Y,~step,~land), +ctx: X, +book: Targets.Table, +n: Nat, +on: Bool, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +color: Bool, +k: C.KindOfMan, +tail: Rows, +acc: Y, good: Targets.Good(n, book)) ->
    {scan_from(~X, ~Y, ~step, ~land, ctx, M.occupied(t), book, n, on, t, w, r, ep, h, a, color, k, fold(~X, ~Y, ~step, ctx, tail, acc)) ==
     fold(~X, ~Y, ~step, ctx, own(n, on, t, w, r, ep, h, a, color, k, tail), acc) : Y}:
  match on:
    case False{}: {==}
    case True{}:
      +q = dests(n, t, w, r, ep, h, a, color, k)
      %assoc(~X, ~Y, ~step, ctx, q, tail, acc) :
        {scan_from(~X, ~Y, ~step, ~land, ctx, M.occupied(t), book, n, True{}, t, w, r, ep, h, a, color, k, fold(~X, ~Y, ~step, ctx, tail, acc)) == _ : Y}
      +rule = Targets.rule(w, r, k)
      +v = fold(~X, ~Y, ~step, ctx, tail, acc)
      +src = {Source{ctx, M.occupied(t), t, w, r, ep, h, a, color, k} : Input<X>}
      Equal.trans(Y,
        scan_from(~X, ~Y, ~step, ~land, ctx, M.occupied(t), book, n, True{}, t, w, r, ep, h, a, color, k, v),
        visit(~X, ~Y, ~step, ~land, ctx, M.occupied(t), candidates(n, w, r, a, k, Targets.End{}), t, w, r, ep, h, a, color, k, v),
        fold(~X, ~Y, ~step, ctx, q, v),
        Targets.sought(~Input<X>, ~Y, ~(x => bs => y => apply(~X, ~Y, ~step, ~land, x, bs, y)), src, book, n, rule, a, a, Targets.lane(a), v, good),
        visited(~X, ~Y, ~step, ~land, ~agrees, ctx, n, w, r, a, k, Targets.End{}, t, ep, h, color, v))

# The law emits rows from high squares to low ones. A fold starts
# at the tail, so a forward pass over the sparse board visits the
# sources in exactly the order needed by the accumulator.
def sweep(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, ~land: Land(X,Y), +ctx: X, +o: M.Occupancy, +book: Targets.Table, cells: B.Board, n: Nat, +a: U32,
          +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, acc: Y) -> Y:
  match cells n:
    case B.End{_} _: acc
    case B.Occupied{_, _, _, _} 0n: acc
    case B.Occupied{_, +color, k, +rest} 1n++j:
      +d = B.gap(rest)
      next = scan_from(~X, ~Y, ~step, ~land, ctx, o, book, 64n, Bool.not(Bool.xor(w, color)), t, w, r, ep, h, a, color, k, acc)
      sweep(~X, ~Y, ~step, ~land, ctx, o, book, rest, Nat.sub(j, d), S.offset(Nat.min(j, d), U32.inc(a)), t, w, r, ep, h, next)

def swept(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, ~land: Land(X,Y), ~agrees: Agrees(~X,~Y,~step,~land), +ctx: X, +book: Targets.Table, +cells: B.Board, +n: Nat, +a: U32, +xs: S.Men,
          +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +acc: Y, +valid: Targets.Good(64n, book)) ->
    {sweep(~X, ~Y, ~step, ~land, ctx, M.occupied(t), book, cells, n, a, t, w, r, ep, h, fold(~X, ~Y, ~step, ctx, from_men(xs, t, w, r, ep, h), acc)) ==
     fold(~X, ~Y, ~step, ctx, from_men(B.collect(cells, n, a, xs), t, w, r, ep, h), acc) : Y}:
  match cells n:
    case B.End{_} _: {==}
    case B.Occupied{_, _, _, _} 0n: {==}
    case B.Occupied{_, +color, +k, +rest} 1n++j:
      +on = Bool.not(Bool.xor(w, color))
      +tail = from_men(xs, t, w, r, ep, h)
      +d = B.gap(rest)
      +m = Nat.sub(j, d)
      +b = S.offset(Nat.min(j, d), U32.inc(a))
      +ys = {S.Man{a, color, k} <> xs : S.Men}
      +x = scan_from(~X, ~Y, ~step, ~land, ctx, M.occupied(t), book, 64n, on, t, w, r, ep, h, a, color, k, fold(~X, ~Y, ~step, ctx, tail, acc))
      +y = fold(~X, ~Y, ~step, ctx, from_men(ys, t, w, r, ep, h), acc)
      %Equal.sym(Y, x, y, scan_exact(~X, ~Y, ~step, ~land, ~agrees, ctx, book, 64n, on, t, w, r, ep, h, a, color, k, tail, acc, valid)) :
        {sweep(~X, ~Y, ~step, ~land, ctx, M.occupied(t), book, rest, m, b, t, w, r, ep, h, _) ==
         fold(~X, ~Y, ~step, ctx, from_men(B.collect(rest, m, b, ys), t, w, r, ep, h), acc) : Y}
      swept(~X, ~Y, ~step, ~land, ~agrees, ctx, book, rest, m, b, ys, t, w, r, ep, h, acc, valid)

def load(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, ~land: Land(X,Y), +ctx: X, book: Targets.Table, p: Position, acc: Y) -> Y:
  match p:
    case Pos{+t, w, r, ep, h}:
      +d = B.gap(t)
      sweep(~X, ~Y, ~step, ~land, ctx, M.occupied(t), book, t, Nat.sub(64n, d), S.offset(Nat.min(64n, d), 0), t, w, r, ep, h, acc)

def loaded(~X: Data, ~Y: Data, ~step: X -> Row -> Y -> Y, ~land: Land(X,Y), ~agrees: Agrees(~X,~Y,~step,~land), +ctx: X, +book: Targets.Table, +p: Position, +acc: Y, valid: Targets.Good(64n, book)) ->
    {load(~X, ~Y, ~step, ~land, ctx, book, p, acc) == fold(~X, ~Y, ~step, ctx, rows(p), acc) : Y}:
  match p:
    case Pos{+t, +w, +r, +ep, +h}:
      +d = B.gap(t)
      swept(~X, ~Y, ~step, ~land, ~agrees, ctx, book, t, Nat.sub(64n, d), S.offset(Nat.min(64n, d), 0), [], t, w, r, ep, h, acc, valid)

# The only one-off caller checks terminal positions with bare kings.
# Whole graphs use load so the move list is never materialized.
def moves(p: Position) -> Rows: rows(p)

def exact(+p: Position) -> {dense(moves(p)) == F.all_moves(expand(p)) : E.Rows}:
  rows_exact(p)

def no_moves(xs: Rows) -> Bool:
  match xs:
    case Nil{}: True{}
    case _ <> _: False{}

def empty_exact(+xs: Rows) -> {no_moves(xs) == L.no_moves(dense(xs)) : Bool}:
  match xs:
    case Nil{}: {==}
    case _ <> _: {==}

def checked(p: Position) -> Bool:
  match p:
    case Pos{t, w, _, _, _}: Bool.not(Safety.safe(t, w))

def checked_exact(+p: Position) -> {checked(p) == F.in_check(expand(p)) : Bool}:
  match p:
    case Pos{+t, +w, _, _, _}:
      %Safety.safe_exact(t, w) : {checked(p) == Bool.not(_) : Bool}
      {==}

def mate(empty: Bool, p: Position) -> Bool:
  match empty:
    case False{}: False{}
    case True{}: checked(p)

def mate_exact(+empty: Bool, +p: Position) -> {mate(empty, p) == F.mate(empty, expand(p)) : Bool}:
  match empty:
    case True{}: checked_exact(p)
    case False{}: {==}
