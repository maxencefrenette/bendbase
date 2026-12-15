import Base
import ../laws/move_rules.bend as C
import ../laws/laws.bend as L
import ./move_exact.bend as E
import ./board_attacks.bend as Attack
import ./sparse_safety.bend as Safety
import ./occupied_squares.bend as S

# Hoist the source lookup out of both inner loops. A vacant square
# contributes no moves at any destination or promotion.
def guarded(ok: Bool, run: Unit -> E.Rows) -> E.Rows:
  match ok:
    case False{}: []
    case True{}: run(Unit{})

def in_check(p: C.Position) -> Bool:
  match p:
    case C.Pos{b, w, _, _, _}: Bool.not(Safety.safe(b, w))

def check_exact(+p: C.Position) -> {in_check(p) == L.in_check(p) : Bool}:
  match p:
    case C.Pos{+b, +w, _, _, _}:
      Equal.cong(Bool, Bool, Bool.not, Safety.safe(b, w), C.king_safe(64n, b, w), Safety.safe_exact(b, w))

# A vertex with legal moves cannot be mate. Avoid a second attack scan there.
def mate(empty: Bool, p: C.Position) -> Bool:
  match empty:
    case False{}: False{}
    case True{}: in_check(p)

def mate_flag(+empty: Bool, +check: Bool) -> {Bool.pick(Bool, empty, check, False{}) == check && empty : Bool}:
  match empty check:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def mate_exact(+empty: Bool, +p: C.Position) -> {mate(empty, p) == L.in_check(p) && empty : Bool}:
  match empty:
    case False{}: mate_flag(False{}, L.in_check(p))
    case True{}: Equal.trans(Bool, in_check(p), L.in_check(p), L.in_check(p) && True{}, check_exact(p), mate_flag(True{}, L.in_check(p)))

# Read the updated board once for both king safety and the returned move.
def checked(w: Bool, +r: C.MoveResult) -> E.Rows:
  match r:
    case C.Played{_, C.Pos{board, _, _, _, _}, _}: guarded(Safety.safe(board, w), u => [r])

def finish(board: C.Board, +w: Bool, rights: U32, h: Nat, a: U32, b: U32, z: U32, k: C.KindOfMan) -> E.Rows:
  checked(w, C.result(board, w, rights, h, a, b, z, k))

def candidate(+board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +z: U32, c: C.Cell) -> E.Rows:
  match c:
    case C.Vacant{}: []
    case C.Man{color, +k}:
      guarded(Bool.not(Bool.xor(w, color)) && C.target_ok(w, C.at(board, b)),
        u => guarded(Attack.geometry(board, r, w, ep, a, b, z, k), v => finish(board, w, r, h, a, b, z, k)))

def choose_row(ok: Bool, +board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat,
               +a: U32, +b: U32, +z: U32, c: C.Cell) -> E.Rows:
  match ok:
    case False{}: []
    case True{}: candidate(board, w, r, ep, h, a, b, z, c)

def row(+src_ok: Bool, +board: C.Board, +w: Bool, +rights: U32, +ep: U32, +h: Nat,
        +a: U32, +b: U32, +z: U32, cell: C.Cell) -> E.Rows:
  choose_row(src_ok && U32.is_lt(b, 64), board, w, rights, ep, h, a, b, z, cell)

def codes(+ok: Bool, +board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat,
          +a: U32, +b: U32, +c: C.Cell, n: Nat) -> E.Rows:
  match n:
    case 0n: []
    case 1n++i: E.append(row(ok, board, w, r, ep, h, a, b, U32.from_nat(i), c), codes(ok, board, w, r, ep, h, a, b, c, i))

# Hoist source, target, and turn checks out of the promotion loop. On a
# pawnless board the only legal promotion code is zero.
def attempt(inside: Bool, +board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +z: U32) -> E.Rows:
  guarded(inside, u => guarded(Attack.geometry(board, r, w, ep, a, b, z, k), v => finish(board, w, r, h, a, b, z, k)))

def alternatives(+inside: Bool, +board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, n: Nat) -> E.Rows:
  match n:
    case 0n: []
    case 1n++i: E.append(attempt(inside, board, w, r, ep, h, a, b, k, U32.from_nat(i)), alternatives(inside, board, w, r, ep, h, a, b, k, i))

def options(inside: Bool, +board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan) -> E.Rows:
  match inside k:
    case False{} _: []
    case True{} C.Pawn{}: alternatives(True{}, board, w, r, ep, h, a, b, C.Pawn{}, 5n)
    case True{} _: alternatives(True{}, board, w, r, ep, h, a, b, k, 1n)

def options_exact(+inside: Bool, +board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan) ->
    {options(inside, board, w, r, ep, h, a, b, k) == alternatives(inside, board, w, r, ep, h, a, b, k, 5n) : E.Rows}:
  match inside k:
    case False{} _: {==}
    case True{} C.Pawn{}: {==}
    case True{} C.King{}: {==}
    case True{} C.Queen{}: {==}
    case True{} C.Rook{}: {==}
    case True{} C.Bishop{}: {==}
    case True{} C.Knight{}: {==}

def target(+ok: Bool, +board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, c: C.Cell) -> E.Rows:
  match c:
    case C.Vacant{}: []
    case C.Man{color, k}:
      inside = (ok && U32.is_lt(b, 64)) && (Bool.not(Bool.xor(w, color)) && C.target_ok(w, C.at(board, b)))
      options(inside, board, w, r, ep, h, a, b, k)

def dests(+ok: Bool, +board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +c: C.Cell, n: Nat) -> E.Rows:
  match n:
    case 0n: []
    case 1n++i: E.append(target(ok, board, w, r, ep, h, a, U32.from_nat(i), c), dests(ok, board, w, r, ep, h, a, c, i))

def source(n: Nat, +board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, c: C.Cell) -> E.Rows:
  match c:
    case C.Vacant{}: []
    case C.Man{color, k}: dests(U32.is_lt(a, 64), board, w, r, ep, h, a, C.Man{color, k}, n)

def sources(+board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, n: Nat) -> E.Rows:
  match n:
    case 0n: []
    case 1n++i:
      +a = U32.from_nat(i)
      E.append(source(64n, board, w, r, ep, h, a, C.at(board, a)), sources(board, w, r, ep, h, i))

def own_source(n: Nat, ours: Bool, board: C.Board, w: Bool, r: U32, ep: U32, h: Nat, a: U32, color: Bool, k: C.KindOfMan) -> E.Rows:
  match ours:
    case False{}: []
    case True{}: source(n, board, w, r, ep, h, a, C.Man{color, k})

def from_men(xs: S.Men, +board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat) -> E.Rows:
  match xs:
    case Nil{}: []
    case S.Man{a, +color, k} <> rest:
      E.append(own_source(64n, Bool.not(Bool.xor(w, color)), board, w, r, ep, h, a, color, k), from_men(rest, board, w, r, ep, h))

def all_moves(p: C.Position) -> E.Rows:
  match p:
    case C.Pos{+board, w, r, ep, h}: from_men(S.occupied(board), board, w, r, ep, h)

def moves(p: C.Position, n: Nat) -> E.Rows:
  match p:
    case C.Pos{board, w, r, ep, h}: sources(board, w, r, ep, h, n)

def join(+a: E.Rows, +b: E.Rows, +c: E.Rows, +d: E.Rows, lhs: {a == b : E.Rows}, rhs: {c == d : E.Rows}) ->
    {E.append(a, c) == E.append(b, d) : E.Rows}:
  %lhs : {E.append(a, c) == E.append(_, d) : E.Rows}
  %rhs : {E.append(a, c) == E.append(a, _) : E.Rows}
  {==}

def guards_exact(+first: Bool, +geom: Bool, +safe: Bool, +r: C.MoveResult) ->
    {guarded(first, u => guarded(geom, v => guarded(safe, t => [r]))) == C.accept(first && geom && safe, r) : E.Rows}:
  match first geom safe:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

def candidate_exact(+board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +z: U32, +c: C.Cell) ->
    {candidate(board, w, r, ep, h, a, b, z, c) == C.candidate(board, w, r, ep, h, a, b, z, c) : E.Rows}:
  match c:
    case C.Vacant{}: {==}
    case C.Man{+color, +k}:
      +after = C.after_piece(board, w, k, a, b, z)
      +first = Bool.not(Bool.xor(w, color)) && C.target_ok(w, C.at(board, b))
      +geom = C.geometry(board, r, w, ep, a, b, z, k)
      +played = C.result(board, w, r, h, a, b, z, k)
      %Equal.sym(Bool, Attack.geometry(board, r, w, ep, a, b, z, k), geom, Attack.geometry_exact(board, r, w, ep, a, b, z, k)) :
        {guarded(first, u => guarded(_, v => finish(board, w, r, h, a, b, z, k))) == C.accept(first && geom && C.king_safe(64n, after, w), played) : E.Rows}
      %Equal.sym(Bool, Safety.safe(after, w), C.king_safe(64n, after, w), Safety.safe_exact(after, w)) :
        {guarded(first, u => guarded(geom, v => guarded(_, t => [played]))) == C.accept(first && geom && C.king_safe(64n, after, w), played) : E.Rows}
      guards_exact(Bool.not(Bool.xor(w, color)) && C.target_ok(w, C.at(board, b)), C.geometry(board, r, w, ep, a, b, z, k),
        C.king_safe(64n, C.after_piece(board, w, k, a, b, z), w), C.result(board, w, r, h, a, b, z, k))

def chosen(+ok: Bool, +board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +z: U32) ->
    {choose_row(ok, board, w, r, ep, h, a, b, z, C.at(board, a)) == C.on_board(ok, board, w, r, ep, h, a, b, z) : E.Rows}:
  match ok:
    case False{}: {==}
    case True{}: candidate_exact(board, w, r, ep, h, a, b, z, C.at(board, a))

def codes_exact(+board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +n: Nat) ->
    {codes(U32.is_lt(a, 64), board, w, r, ep, h, a, b, C.at(board, a), n) == E.promotions(C.Pos{board, w, r, ep, h}, a, b, n) : E.Rows}:
  match n:
    case 0n: {==}
    case 1n++i:
      +z = U32.from_nat(i)
      +p = {C.Pos{board, w, r, ep, h} : C.Position}
      +ok = U32.is_lt(a, 64)
      +c = C.at(board, a)
      join(row(ok, board, w, r, ep, h, a, b, z, c), C.reference(p, C.Step{a, b, z}),
        codes(ok, board, w, r, ep, h, a, b, c, i), E.promotions(p, a, b, i),
        chosen(ok && U32.is_lt(b, 64), board, w, r, ep, h, a, b, z), codes_exact(board, w, r, ep, h, a, b, i))

def vacant_choice(+ok: Bool, +board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +z: U32) ->
    {choose_row(ok, board, w, r, ep, h, a, b, z, C.Vacant{}) == [] : E.Rows}:
  match ok:
    case False{}: {==}
    case True{}: {==}

def vacant_codes(+ok: Bool, +board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +n: Nat) ->
    {codes(ok, board, w, r, ep, h, a, b, C.Vacant{}, n) == [] : E.Rows}:
  match n:
    case 0n: {==}
    case 1n++i:
      join(row(ok, board, w, r, ep, h, a, b, U32.from_nat(i), C.Vacant{}), [], codes(ok, board, w, r, ep, h, a, b, C.Vacant{}, i), [],
        vacant_choice(ok && U32.is_lt(b, 64), board, w, r, ep, h, a, b, U32.from_nat(i)), vacant_codes(ok, board, w, r, ep, h, a, b, i))

def gate_exact(+ok: Bool, +board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +color: Bool, +z: U32) ->
    {attempt(ok && (Bool.not(Bool.xor(w, color)) && C.target_ok(w, C.at(board, b))), board, w, r, ep, h, a, b, k, z) ==
     choose_row(ok, board, w, r, ep, h, a, b, z, C.Man{color, k}) : E.Rows}:
  match ok:
    case False{}: {==}
    case True{}: {==}

def alternatives_exact(+ok: Bool, +board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +color: Bool, +n: Nat) ->
    {alternatives((ok && U32.is_lt(b, 64)) && (Bool.not(Bool.xor(w, color)) && C.target_ok(w, C.at(board, b))), board, w, r, ep, h, a, b, k, n) ==
     codes(ok, board, w, r, ep, h, a, b, C.Man{color, k}, n) : E.Rows}:
  match n:
    case 0n: {==}
    case 1n++i:
      +gate = ok && U32.is_lt(b, 64)
      +on = gate && (Bool.not(Bool.xor(w, color)) && C.target_ok(w, C.at(board, b)))
      +z = U32.from_nat(i)
      +c = {C.Man{color, k} : C.Cell}
      join(attempt(on, board, w, r, ep, h, a, b, k, z), row(ok, board, w, r, ep, h, a, b, z, c),
        alternatives(on, board, w, r, ep, h, a, b, k, i), codes(ok, board, w, r, ep, h, a, b, c, i),
        gate_exact(gate, board, w, r, ep, h, a, b, k, color, z), alternatives_exact(ok, board, w, r, ep, h, a, b, k, color, i))

def target_codes(+ok: Bool, +board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +c: C.Cell) ->
    {target(ok, board, w, r, ep, h, a, b, c) == codes(ok, board, w, r, ep, h, a, b, c, 5n) : E.Rows}:
  match c:
    case C.Vacant{}: Equal.sym(E.Rows, codes(ok, board, w, r, ep, h, a, b, C.Vacant{}, 5n), [], vacant_codes(ok, board, w, r, ep, h, a, b, 5n))
    case C.Man{+color, +k}:
      +on = (ok && U32.is_lt(b, 64)) && (Bool.not(Bool.xor(w, color)) && C.target_ok(w, C.at(board, b)))
      Equal.trans(E.Rows, options(on, board, w, r, ep, h, a, b, k), alternatives(on, board, w, r, ep, h, a, b, k, 5n),
        codes(ok, board, w, r, ep, h, a, b, C.Man{color, k}, 5n), options_exact(on, board, w, r, ep, h, a, b, k), alternatives_exact(ok, board, w, r, ep, h, a, b, k, color, 5n))

def dests_exact(+board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +n: Nat) ->
    {dests(U32.is_lt(a, 64), board, w, r, ep, h, a, C.at(board, a), n) == E.destinations(C.Pos{board, w, r, ep, h}, a, n) : E.Rows}:
  match n:
    case 0n: {==}
    case 1n++i:
      +b = U32.from_nat(i)
      +p = {C.Pos{board, w, r, ep, h} : C.Position}
      +ok = U32.is_lt(a, 64)
      +c = C.at(board, a)
      join(target(ok, board, w, r, ep, h, a, b, c), E.promotions(p, a, b, 5n),
        dests(ok, board, w, r, ep, h, a, c, i), E.destinations(p, a, i),
        Equal.trans(E.Rows, target(ok, board, w, r, ep, h, a, b, c), codes(ok, board, w, r, ep, h, a, b, c, 5n), E.promotions(p, a, b, 5n),
          target_codes(ok, board, w, r, ep, h, a, b, c), codes_exact(board, w, r, ep, h, a, b, 5n)), dests_exact(board, w, r, ep, h, a, i))

def vacant_dests(+ok: Bool, +board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +n: Nat) ->
    {dests(ok, board, w, r, ep, h, a, C.Vacant{}, n) == [] : E.Rows}:
  match n:
    case 0n: {==}
    case 1n++i: vacant_dests(ok, board, w, r, ep, h, a, i)

def source_dests(+n: Nat, +board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +c: C.Cell) ->
    {source(n, board, w, r, ep, h, a, c) == dests(U32.is_lt(a, 64), board, w, r, ep, h, a, c, n) : E.Rows}:
  match c:
    case C.Vacant{}: Equal.sym(E.Rows, dests(U32.is_lt(a, 64), board, w, r, ep, h, a, C.Vacant{}, n), [],
      vacant_dests(U32.is_lt(a, 64), board, w, r, ep, h, a, n))
    case C.Man{color, k}: {==}

def sources_exact(+board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +n: Nat) ->
    {sources(board, w, r, ep, h, n) == E.sources(C.Pos{board, w, r, ep, h}, n) : E.Rows}:
  match n:
    case 0n: {==}
    case 1n++i:
      +p = {C.Pos{board, w, r, ep, h} : C.Position}
      +a = U32.from_nat(i)
      +c = C.at(board, a)
      +one = source(64n, board, w, r, ep, h, a, c)
      join(one, E.destinations(p, a, 64n), sources(board, w, r, ep, h, i), E.sources(p, i),
        Equal.trans(E.Rows, one, dests(U32.is_lt(a, 64), board, w, r, ep, h, a, c, 64n), E.destinations(p, a, 64n),
          source_dests(64n, board, w, r, ep, h, a, c), dests_exact(board, w, r, ep, h, a, 64n)), sources_exact(board, w, r, ep, h, i))

def off_square(+on: Bool, +board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan) ->
    {options(on && False{}, board, w, r, ep, h, a, b, k) == [] : E.Rows}:
  match on:
    case False{}: {==}
    case True{}: {==}

def off_target(+ok: Bool, +w: Bool, +color: Bool, +board: C.Board, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan,
               enemy: {Bool.not(Bool.xor(w, color)) == False{} : Bool}) ->
    {target(ok, board, w, r, ep, h, a, b, C.Man{color, k}) == [] : E.Rows}:
  %Equal.sym(Bool, Bool.not(Bool.xor(w, color)), False{}, enemy) :
    {options((ok && U32.is_lt(b, 64)) && (_ && C.target_ok(w, C.at(board, b))), board, w, r, ep, h, a, b, k) == [] : E.Rows}
  off_square(ok && U32.is_lt(b, 64), board, w, r, ep, h, a, b, k)

def enemy_dests(+n: Nat, +board: C.Board, +w: Bool, +color: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +k: C.KindOfMan,
                +enemy: {Bool.not(Bool.xor(w, color)) == False{} : Bool}) ->
    {dests(U32.is_lt(a, 64), board, w, r, ep, h, a, C.Man{color, k}, n) == [] : E.Rows}:
  match n:
    case 0n: {==}
    case 1n++j:
      +b = U32.from_nat(j)
      +ok = U32.is_lt(a, 64)
      +c = {C.Man{color, k} : C.Cell}
      join(target(ok, board, w, r, ep, h, a, b, c), [], dests(ok, board, w, r, ep, h, a, c, j), [],
        off_target(ok, w, color, board, r, ep, h, a, b, k, enemy), enemy_dests(j, board, w, color, r, ep, h, a, k, enemy))

def own_exact(+n: Nat, +ours: Bool, +board: C.Board, +w: Bool, +color: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +k: C.KindOfMan,
              eq: {Bool.not(Bool.xor(w, color)) == ours : Bool}) ->
    {own_source(n, ours, board, w, r, ep, h, a, color, k) == source(n, board, w, r, ep, h, a, C.Man{color, k}) : E.Rows}:
  match ours:
    case True{}: {==}
    case False{}: Equal.sym(E.Rows, source(n, board, w, r, ep, h, a, C.Man{color, k}), [], enemy_dests(n, board, w, color, r, ep, h, a, k, eq))

def from_step(+c: C.Cell, +a: U32, +rest: S.Men, +board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat) ->
    {from_men(S.keep(c, a, rest), board, w, r, ep, h) == E.append(source(64n, board, w, r, ep, h, a, c), from_men(rest, board, w, r, ep, h)) : E.Rows}:
  match c:
    case C.Vacant{}: {==}
    case C.Man{+color, +k}:
      +ours = Bool.not(Bool.xor(w, color))
      Equal.cong(E.Rows, E.Rows, xs => E.append(xs, from_men(rest, board, w, r, ep, h)),
        own_source(64n, ours, board, w, r, ep, h, a, color, k), source(64n, board, w, r, ep, h, a, c), own_exact(64n, ours, board, w, color, r, ep, h, a, k, {==}))

def from_exact(+n: Nat, +board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat) ->
    {from_men(S.gather(S.reference_sites(n), board, []), board, w, r, ep, h) == sources(board, w, r, ep, h, n) : E.Rows}:
  match n:
    case 0n: {==}
    case 1n++j:
      +a = U32.from_nat(j)
      +c = C.at(board, a)
      +rest = S.gather(S.reference_sites(j), board, [])
      %Equal.sym(E.Rows, from_men(S.keep(c, a, rest), board, w, r, ep, h), E.append(source(64n, board, w, r, ep, h, a, c), from_men(rest, board, w, r, ep, h)),
        from_step(c, a, rest, board, w, r, ep, h)) : {_ == sources(board, w, r, ep, h, 1n+j) : E.Rows}
      Equal.cong(E.Rows, E.Rows, xs => E.append(source(64n, board, w, r, ep, h, a, c), xs),
        from_men(rest, board, w, r, ep, h), sources(board, w, r, ep, h, j), from_exact(j, board, w, r, ep, h))

def all_exact(+p: C.Position) -> {all_moves(p) == moves(p, 64n) : E.Rows}:
  match p:
    case C.Pos{+board, +w, +r, +ep, +h}:
      %Equal.sym(S.Men, S.occupied(board), S.gather(S.reference_sites(64n), board, []), S.occupied_exact(board)) :
        {from_men(_, board, w, r, ep, h) == sources(board, w, r, ep, h, 64n) : E.Rows}
      from_exact(64n, board, w, r, ep, h)

def exact(+p: C.Position, +n: Nat) -> {moves(p, n) == E.moves_to(p, n) : E.Rows}:
  match p:
    case C.Pos{+board, +w, +r, +ep, +h}: sources_exact(board, w, r, ep, h, n)

def reference(+p: C.Position) -> {all_moves(p) == E.moves_to(p, 64n) : E.Rows}:
  Equal.trans(E.Rows, all_moves(p), moves(p, 64n), E.moves_to(p, 64n), all_exact(p), exact(p, 64n))
