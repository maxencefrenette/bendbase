import Base
import ../laws/move_rules.bend as C
import ./move_exact.bend as E

# Hoist the source lookup out of both inner loops. A vacant square
# contributes no moves at any destination or promotion.
def guarded(ok: Bool, run: Unit -> E.Rows) -> E.Rows:
  match ok:
    case False{}: []
    case True{}: run(Unit{})

# Only a square containing the moving king needs a scan for attackers.
def square_safe(king: Bool, board: C.Board, w: Bool, s: U32) -> Bool:
  match king:
    case False{}: True{}
    case True{}: Bool.not(C.attacked(board, 64n, Bool.not(w), s))

def safe(n: Nat, +board: C.Board, +w: Bool) -> Bool:
  match n:
    case 0n: True{}
    case 1n++p:
      +s = U32.from_nat(p)
      square_safe(C.owns(~C.is_king, w, C.at(board, s)), board, w, s) && safe(p, board, w)

def square_exact(+king: Bool, +board: C.Board, +w: Bool, +s: U32) ->
    {square_safe(king, board, w, s) == Bool.not(king) || Bool.not(C.attacked(board, 64n, Bool.not(w), s)) : Bool}:
  match king:
    case False{}: {==}
    case True{}: {==}

def safe_exact(+n: Nat, +board: C.Board, +w: Bool) -> {safe(n, board, w) == C.king_safe(n, board, w) : Bool}:
  match n:
    case 0n: {==}
    case 1n++p:
      +s = U32.from_nat(p)
      +king = C.owns(~C.is_king, w, C.at(board, s))
      %square_exact(king, board, w, s) : {square_safe(king, board, w, s) && safe(p, board, w) == _ && C.king_safe(p, board, w) : Bool}
      Equal.cong(Bool, Bool, b => square_safe(king, board, w, s) && b, safe(p, board, w), C.king_safe(p, board, w), safe_exact(p, board, w))

def finish(+board: C.Board, +w: Bool, +rights: U32, +h: Nat, +a: U32, +b: U32, +z: U32, +k: C.KindOfMan) -> E.Rows:
  guarded(safe(64n, C.after_piece(board, w, k, a, b, z), w),
    u => [C.result(board, w, rights, h, a, b, z, k)])

def candidate(+board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +z: U32, c: C.Cell) -> E.Rows:
  match c:
    case C.Vacant{}: []
    case C.Man{color, +k}:
      guarded(Bool.not(Bool.xor(w, color)) && C.target_ok(w, C.at(board, b)),
        u => guarded(C.geometry(board, r, w, ep, a, b, z, k), v => finish(board, w, r, h, a, b, z, k)))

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
  guarded(inside, u => guarded(C.geometry(board, r, w, ep, a, b, z, k), v => finish(board, w, r, h, a, b, z, k)))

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

def source(+board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, c: C.Cell) -> E.Rows:
  match c:
    case C.Vacant{}: []
    case C.Man{color, k}: dests(U32.is_lt(a, 64), board, w, r, ep, h, a, C.Man{color, k}, 64n)

def sources(+board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, n: Nat) -> E.Rows:
  match n:
    case 0n: []
    case 1n++i:
      +a = U32.from_nat(i)
      E.append(source(board, w, r, ep, h, a, C.at(board, a)), sources(board, w, r, ep, h, i))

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
      %Equal.sym(Bool, safe(64n, after, w), C.king_safe(64n, after, w), safe_exact(64n, after, w)) :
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

def source_dests(+board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +c: C.Cell) ->
    {source(board, w, r, ep, h, a, c) == dests(U32.is_lt(a, 64), board, w, r, ep, h, a, c, 64n) : E.Rows}:
  match c:
    case C.Vacant{}: Equal.sym(E.Rows, dests(U32.is_lt(a, 64), board, w, r, ep, h, a, C.Vacant{}, 64n), [],
      vacant_dests(U32.is_lt(a, 64), board, w, r, ep, h, a, 64n))
    case C.Man{color, k}: {==}

def sources_exact(+board: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +n: Nat) ->
    {sources(board, w, r, ep, h, n) == E.sources(C.Pos{board, w, r, ep, h}, n) : E.Rows}:
  match n:
    case 0n: {==}
    case 1n++i:
      +p = {C.Pos{board, w, r, ep, h} : C.Position}
      +a = U32.from_nat(i)
      +c = C.at(board, a)
      +one = source(board, w, r, ep, h, a, c)
      join(one, E.destinations(p, a, 64n), sources(board, w, r, ep, h, i), E.sources(p, i),
        Equal.trans(E.Rows, one, dests(U32.is_lt(a, 64), board, w, r, ep, h, a, c, 64n), E.destinations(p, a, 64n),
          source_dests(board, w, r, ep, h, a, c), dests_exact(board, w, r, ep, h, a, 64n)), sources_exact(board, w, r, ep, h, i))

def exact(+p: C.Position, +n: Nat) -> {moves(p, n) == E.moves_to(p, n) : E.Rows}:
  match p:
    case C.Pos{+board, +w, +r, +ep, +h}: sources_exact(board, w, r, ep, h, n)
