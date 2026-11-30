import Base
import ../laws/move_rules.bend as C
import ./material_weight.bend as W
import ./pawn_progress.bend as R
import ./pawnless_moves.bend as P
import ./three_man_move.bend as Three
import ./king_safety.bend as K
import ./kvk_move.bend as Move
import ./move_exact.bend as E
import ./three_man_moves_fast.bend as Fast

type Promotion is Data:
  Ordinary{}
  Knight{}
  Bishop{}
  Rook{}
  Queen{}

def code(k: Promotion) -> U32:
  match k:
    case Ordinary{}: 0
    case Knight{}: 1
    case Bishop{}: 2
    case Rook{}: 3
    case Queen{}: 4

def Step(+h: Nat, +rank: Nat, row: C.MoveResult) -> Data:
  match row:
    case C.Played{_, +q, +zero}:
      Sigma<&2, &2, W.Le(P.charge(zero, R.rank(q)), rank), _ => {C.clock(q) == C.next_clock(h, zero) : Nat}>

def All(+h: Nat, +rank: Nat, xs: E.Rows) -> Data:
  match xs:
    case Nil{}: Unit
    case row <> tail: Sigma<&2, &2, Step(h, rank, row), _ => All(h, rank, tail)>

def special(+b: C.Board, +w: Bool, +a: U32, +d: U32, +castle: Bool, +ep: Bool) ->
    W.Le(R.travel(C.special_squares(b, w, a, d, castle, ep), 0), R.travel(b, 0)):
  match castle ep:
    case True{} _:
      +r = U32.to_nat(C.castle_rook(a, d))
      +mid = U32.to_nat(((a + d) / 2 : U32))
      +lift = W.set(b, r, C.Vacant{})
      W.trans(R.travel(W.set(lift, mid, C.Man{w, C.Rook{}}), 0), R.travel(lift, 0), R.travel(b, 0),
        R.inserted(lift, 0, mid, C.Man{w, C.Rook{}}), R.inserted(b, 0, r, C.Vacant{}))
    case False{} True{}: R.inserted(b, 0, U32.to_nat(C.beside(a, d)), C.Vacant{})
    case False{} False{}: W.refl(R.travel(b, 0))

def ordinary_cost(+s: U32, +w: Bool, +k: C.KindOfMan, no: {C.is_pawn(k) == False{} : Bool}) -> {R.cost(s, C.Man{w, k}) == 0n : Nat}:
  match k:
    case C.Pawn{}: Empty.absurd({R.cost(s, C.Man{w, k}) == 0n : Nat}, Move.absurd_bool(Equal.sym(Bool, True{}, False{}, no)))
    case C.King{}: {==}
    case C.Queen{}: {==}
    case C.Rook{}: {==}
    case C.Bishop{}: {==}
    case C.Knight{}: {==}

def landing_cost(+s: U32, +w: Bool, +k: C.KindOfMan, +tag: Promotion, no: {C.is_pawn(k) == False{} : Bool}) -> {R.cost(s, C.landing(w, k, code(tag))) == 0n : Nat}:
  match tag:
    case Ordinary{}: ordinary_cost(s, w, k, no)
    case Knight{}: {==}
    case Bishop{}: {==}
    case Rook{}: {==}
    case Queen{}: {==}

def ordinary(+b: C.Board, +w: Bool, +k: C.KindOfMan, +a: U32, +d: U32, +tag: Promotion, no: {C.is_pawn(k) == False{} : Bool}) ->
    W.Le(R.travel(C.after_piece(b, w, k, a, d, code(tag)), 0), R.travel(b, 0)):
  +z = code(tag)
  +i = U32.to_nat(d)
  +lift = C.put(b, a, C.Vacant{})
  +land = C.landing(w, k, z)
  +moved = C.put(lift, d, land)
  +after = C.after_piece(b, w, k, a, d, z)
  moved_bound = W.upper(R.travel(moved, 0), Nat.add(R.cost(R.offset(i, 0), land), R.travel(lift, 0)), R.travel(lift, 0),
    Equal.cong(Nat, Nat, n => Nat.add(n, R.travel(lift, 0)), R.cost(R.offset(i, 0), land), 0n, landing_cost(R.offset(i, 0), w, k, tag, no)), R.inserted(lift, 0, i, land))
  W.trans(R.travel(after, 0), R.travel(moved, 0), R.travel(b, 0),
    special(moved, w, a, d, C.is_king(k) && U32.is_eq(C.delta(C.file(a), C.file(d)), 2), C.is_pawn(k) && U32.is_ne(C.file(a), C.file(d)) && C.vacant(C.at(b, d))),
    W.trans(R.travel(moved, 0), R.travel(lift, 0), R.travel(b, 0), moved_bound, R.inserted(b, 0, U32.to_nat(a), C.Vacant{})))

def combine(+zero: Bool, +a: Nat, +b: Nat, +c: Nat, +d: Nat, mat: W.Le(P.charge(zero, a), b), travel: W.Le(c, d)) ->
    W.Le(P.charge(zero, Nat.add(a, c)), Nat.add(b, d)):
  match zero:
    case False{}: R.add_le(a, b, c, d, mat, travel)
    case True{}: R.add_le(1n+a, b, c, d, mat, travel)

def combine_step(+h: Nat, +b: C.Board, +after: C.Board, +w: Bool, +rights: U32, +ep: U32, +next: Nat, +m: C.Move, +zero: Bool,
    step: P.Step(h, W.board(b), C.Played{m, C.Pos{after, w, rights, ep, next}, zero}), travel: W.Le(R.travel(after, 0), R.travel(b, 0))) ->
    Step(h, R.measure(b), C.Played{m, C.Pos{after, w, rights, ep, next}, zero}):
  (bound, clock) = step
  (combine(zero, W.board(after), W.board(b), R.travel(after, 0), R.travel(b, 0), bound, travel), clock)

def child(row: C.MoveResult) -> C.Position:
  match row:
    case C.Played{_, p, _}: p

def pawn_travel(p: C.Position) -> Nat:
  match p:
    case C.Pos{b, _, _, _, _}: R.travel(b, 0)

def combine_result(+h: Nat, +b: C.Board, +row: C.MoveResult, step: P.Step(h, W.board(b), row),
                   travel: W.Le(pawn_travel(child(row)), R.travel(b, 0))) -> Step(h, R.measure(b), row):
  match row:
    case C.Played{+m, C.Pos{+after, +w, +rights, +ep, +next}, +zero}: combine_step(h, b, after, w, rights, ep, next, m, zero, step, travel)

def officer(+b: C.Board, +w: Bool, +rights: U32, +ep: U32, +h: Nat, +a: U32, +d: U32, +tag: Promotion, +color: Bool, +k: C.KindOfMan,
    +no: {C.is_pawn(k) == False{} : Bool}, src: {C.at(b, a) == C.Man{color, k} : C.Cell}, target: {C.target_ok(w, C.at(b, d)) == True{} : Bool},
    geom: {C.geometry(b, rights, w, ep, a, d, code(tag), k) == True{} : Bool}, keep: {C.at(C.put(b, a, C.Vacant{}), d) == C.at(b, d) : C.Cell}) ->
    Step(h, R.measure(b), C.result(b, w, rights, h, a, d, code(tag), k)):
  +z = code(tag)
  step = P.nonpawn_step(b, w, rights, ep, h, a, d, z, color, k, src, no, target, geom, keep)
  combine_result(h, b, C.result(b, w, rights, h, a, d, z, k), step, ordinary(b, w, k, a, d, tag, no))

def pawn_material(+w: Bool, +tag: Promotion) -> W.Le(W.weight(C.landing(w, C.Pawn{}, code(tag))), 3n):
  match tag:
    case Ordinary{}: Unit{}
    case Knight{}: Unit{}
    case Bishop{}: Unit{}
    case Rook{}: Unit{}
    case Queen{}: Unit{}

def en_passant(+b: C.Board, +w: Bool, +a: U32, +d: U32, +ep: Bool) -> W.Le(W.board(C.special_squares(b, w, a, d, False{}, ep)), W.board(b)):
  match ep:
    case False{}: W.refl(W.board(b))
    case True{}:
      +i = U32.to_nat(C.beside(a, d))
      +n = W.board(W.set(b, i, C.Vacant{}))
      +old = W.weight(W.cell(b, i))
      W.trans(n, Nat.add(old, n), W.board(b), W.allowance(old, n), W.write(b, i, C.Vacant{}))

def material(+b: C.Board, +w: Bool, +a: U32, +d: U32, +tag: Promotion, source: {C.at(b, a) == C.Man{w, C.Pawn{}} : C.Cell}) ->
    W.Le(W.board(C.after_piece(b, w, C.Pawn{}, a, d, code(tag))), W.board(b)):
  +z = code(tag)
  +lift = C.put(b, a, C.Vacant{})
  +land = C.landing(w, C.Pawn{}, z)
  +moved = C.put(lift, d, land)
  +n = W.board(moved)
  +j = U32.to_nat(d)
  +old = W.weight(W.cell(lift, j))
  +placed = Nat.add(W.weight(land), W.board(lift))
  +src = C.at(b, a)
  paid = W.lower(Nat.add(W.weight(src), W.board(lift)), 3n+W.board(lift), W.board(b),
    Equal.cong(C.Cell, Nat, c => Nat.add(W.weight(c), W.board(lift)), src, C.Man{w, C.Pawn{}}, source), W.write(b, U32.to_nat(a), C.Vacant{}))
  first = W.trans(n, Nat.add(old, n), placed, W.allowance(old, n), W.write(lift, j, land))
  second = R.add_le(W.weight(land), 3n, W.board(lift), W.board(lift), pawn_material(w, tag), W.refl(W.board(lift)))
  W.trans(W.board(C.after_piece(b, w, C.Pawn{}, a, d, z)), n, W.board(b),
    en_passant(moved, w, a, d, U32.is_ne(C.file(a), C.file(d)) && C.vacant(C.at(b, d))),
    W.trans(n, placed, W.board(b), first, W.trans(placed, 3n+W.board(lift), W.board(b), second, paid)))

def promoted_cost(+s: U32, +w: Bool, +tag: Promotion) -> W.Le(R.cost(s, C.landing(w, C.Pawn{}, code(tag))), R.distance(w, C.rank(s))):
  match tag:
    case Ordinary{}: W.refl(R.distance(w, C.rank(s)))
    case Knight{}: Unit{}
    case Bishop{}: Unit{}
    case Rook{}: Unit{}
    case Queen{}: Unit{}

def travel(+b: C.Board, +w: Bool, +a: U32, +d: U32, +tag: Promotion, +src: {C.at(b, a) == C.Man{w, C.Pawn{}} : C.Cell},
    located_a: {R.offset(U32.to_nat(a), 0) == a : U32}, located_d: {R.offset(U32.to_nat(d), 0) == d : U32},
    progress: W.Le(1n+R.distance(w, C.rank(d)), R.distance(w, C.rank(a)))) ->
    W.Le(1n+R.travel(C.after_piece(b, w, C.Pawn{}, a, d, code(tag)), 0), R.travel(b, 0)):
  +z = code(tag)
  +lift = C.put(b, a, C.Vacant{})
  +land = C.landing(w, C.Pawn{}, z)
  +moved = C.put(lift, d, land)
  +n = R.travel(lift, 0)
  +i = U32.to_nat(a)
  +j = U32.to_nat(d)
  +from = R.distance(w, C.rank(a))
  +to = R.cost(d, land)
  +m = R.travel(moved, 0)
  +end = R.travel(C.after_piece(b, w, C.Pawn{}, a, d, z), 0)
  paid = Equal.trans(Nat, R.cost(R.offset(i, 0), C.at(b, a)), R.cost(a, C.at(b, a)), from,
    Equal.cong(U32, Nat, s => R.cost(s, C.at(b, a)), R.offset(i, 0), a, located_a),
    Equal.cong(C.Cell, Nat, R.cost(a), C.at(b, a), C.Man{w, C.Pawn{}}, src))
  removed = W.lower(Nat.add(R.cost(R.offset(i, 0), C.at(b, a)), n), Nat.add(from, n), R.travel(b, 0),
    Equal.cong(Nat, Nat, x => Nat.add(x, n), R.cost(R.offset(i, 0), C.at(b, a)), from, paid), R.write(b, 0, i, C.Vacant{}))
  placed = W.upper(m, Nat.add(R.cost(R.offset(j, 0), land), n), Nat.add(to, n),
    Equal.cong(U32, Nat, s => Nat.add(R.cost(s, land), n), R.offset(j, 0), d, located_d), R.inserted(lift, 0, j, land))
  closer = W.trans(1n+to, 1n+R.distance(w, C.rank(d)), from, promoted_cost(d, w, tag), progress)
  saved = R.add_le(1n+to, from, n, n, closer, W.refl(n))
  W.trans(1n+end, 1n+m, R.travel(b, 0), special(moved, w, a, d, False{}, U32.is_ne(C.file(a), C.file(d)) && C.vacant(C.at(b, d))),
    W.trans(1n+m, 1n+Nat.add(to, n), R.travel(b, 0), placed, W.trans(1n+Nat.add(to, n), Nat.add(from, n), R.travel(b, 0), saved, removed)))

def pawn(+b: C.Board, +w: Bool, +rights: U32, +ep: U32, +h: Nat, +a: U32, +d: U32, +tag: Promotion,
         +src: {C.at(b, a) == C.Man{w, C.Pawn{}} : C.Cell}, +ca: {R.coordinate(a) == True{} : Bool}, +cd: {R.coordinate(d) == True{} : Bool},
         geom: {C.geometry(b, rights, w, ep, a, d, code(tag), C.Pawn{}) == True{} : Bool}) ->
    Step(h, R.measure(b), C.result(b, w, rights, h, a, d, code(tag), C.Pawn{})):
  +z = code(tag)
  +after = C.after_piece(b, w, C.Pawn{}, a, d, z)
  allowed = K.and_right(Bool.not(Bool.xor(U32.is_eq(C.rank(d), C.choose(w, 7, 0)), U32.is_ne(z, 0))) && U32.is_le(z, 4), C.pawn_step(b, w, ep, a, d), geom)
  closer = travel(b, w, a, d, tag, src, R.located(a, ca), R.located(d, cd), R.pawn_step(b, w, ep, a, d, ca, cd, allowed))
  bound = R.add_le(W.board(after), W.board(b), 1n+R.travel(after, 0), R.travel(b, 0), material(b, w, a, d, tag, src), closer)
  (W.lower(Nat.add(W.board(after), 1n+R.travel(after, 0)), 1n+R.measure(after), R.measure(b), W.succ_right(W.board(after), R.travel(after, 0)), bound), {==})

def chess_step(+b: C.Board, +w: Bool, +rights: U32, +ep: U32, +h: Nat, +a: U32, +d: U32, +tag: Promotion, +color: Bool, +k: C.KindOfMan,
    src: {C.at(b, a) == C.Man{color, k} : C.Cell}, turn: {Bool.not(Bool.xor(w, color)) == True{} : Bool},
    target: {C.target_ok(w, C.at(b, d)) == True{} : Bool}, geom: {C.geometry(b, rights, w, ep, a, d, code(tag), k) == True{} : Bool},
    keep: {C.at(C.put(b, a, C.Vacant{}), d) == C.at(b, d) : C.Cell}, ca: {R.coordinate(a) == True{} : Bool}, cd: {R.coordinate(d) == True{} : Bool}) ->
    Step(h, R.measure(b), C.result(b, w, rights, h, a, d, code(tag), k)):
  match k:
    case C.Pawn{}:
      eq = Equal.cong(Bool, C.Cell, v => C.Man{v, C.Pawn{}}, color, w, Equal.sym(Bool, w, color, Three.turn_color(w, color, turn)))
      pawn(b, w, rights, ep, h, a, d, tag, Equal.trans(C.Cell, C.at(b, a), C.Man{color, C.Pawn{}}, C.Man{w, C.Pawn{}}, src, eq), ca, cd, geom)
    case C.King{}: officer(b, w, rights, ep, h, a, d, tag, color, k, {==}, src, target, geom, keep)
    case C.Queen{}: officer(b, w, rights, ep, h, a, d, tag, color, k, {==}, src, target, geom, keep)
    case C.Rook{}: officer(b, w, rights, ep, h, a, d, tag, color, k, {==}, src, target, geom, keep)
    case C.Bishop{}: officer(b, w, rights, ep, h, a, d, tag, color, k, {==}, src, target, geom, keep)
    case C.Knight{}: officer(b, w, rights, ep, h, a, d, tag, color, k, {==}, src, target, geom, keep)

def candidate(+b: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +d: U32, +tag: Promotion, +c: C.Cell,
              +src: {C.at(b, a) == c : C.Cell}, ca: {R.coordinate(a) == True{} : Bool}, cd: {R.coordinate(d) == True{} : Bool}) ->
    All(h, R.measure(b), C.candidate(b, w, r, ep, h, a, d, code(tag), c)):
  match c:
    case C.Vacant{}: Unit{}
    case C.Man{+color, +k}:
      Move.occupied(xs => All(h, R.measure(b), xs), b, w, r, ep, h, a, d, code(tag), color, k, Unit{},
        +turn => +target => geom => safe =>
          +cell = C.at(b, a)
          home = Equal.trans(Bool, C.target_ok(w, cell), C.target_ok(w, C.Man{color, k}), False{},
            Equal.cong(C.Cell, Bool, C.target_ok(w), cell, C.Man{color, k}, src), P.home_target(w, color, k, turn))
          keep = W.distinct_cell(b, U32.to_nat(a), U32.to_nat(d), C.Vacant{},
            e => P.different(C.target_ok(w), cell, C.at(b, d), home, target, e))
          (chess_step(b, w, r, ep, h, a, d, tag, color, k, src, turn, target, geom, keep, ca, cd), Unit{}))

def on_board(+ok: Bool, +b: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +d: U32, +tag: Promotion,
             ca: {R.coordinate(a) == True{} : Bool}, cd: {R.coordinate(d) == True{} : Bool}) ->
    All(h, R.measure(b), C.on_board(ok, b, w, r, ep, h, a, d, code(tag))):
  match ok:
    case False{}: Unit{}
    case True{}: candidate(b, w, r, ep, h, a, d, tag, C.at(b, a), {==}, ca, cd)

def reference(+p: C.Position, +a: U32, +d: U32, +tag: Promotion, ca: {R.coordinate(a) == True{} : Bool}, cd: {R.coordinate(d) == True{} : Bool}) ->
    All(C.clock(p), R.rank(p), C.reference(p, C.Step{a, d, code(tag)})):
  match p:
    case C.Pos{+b, +w, +r, +ep, +h}: on_board(U32.is_lt(a, 64) && U32.is_lt(d, 64), b, w, r, ep, h, a, d, tag, ca, cd)

def append(+h: Nat, +rank: Nat, +xs: E.Rows, +ys: E.Rows, a: All(h, rank, xs), b: All(h, rank, ys)) -> All(h, rank, E.append(xs, ys)):
  match xs:
    case Nil{}: b
    case r <> +tail:
      (first, rest) = a
      (first, append(h, rank, tail, ys, rest, b))

def with_code(+p: C.Position, +a: U32, +d: U32, +i: Nat, +tag: Promotion, eq: {code(tag) == U32.from_nat(i) : U32},
              ca: {R.coordinate(a) == True{} : Bool}, cd: {R.coordinate(d) == True{} : Bool}, rest: All(C.clock(p), R.rank(p), E.promotions(p, a, d, i))) ->
    All(C.clock(p), R.rank(p), E.promotions(p, a, d, 1n+i)):
  %eq : All(C.clock(p), R.rank(p), E.append(C.reference(p, C.Step{a, d, _}), E.promotions(p, a, d, i)))
  append(C.clock(p), R.rank(p), C.reference(p, C.Step{a, d, code(tag)}), E.promotions(p, a, d, i), reference(p, a, d, tag, ca, cd), rest)

def promotions(+p: C.Position, +a: U32, +d: U32, +ca: {R.coordinate(a) == True{} : Bool}, +cd: {R.coordinate(d) == True{} : Bool}) ->
    All(C.clock(p), R.rank(p), E.promotions(p, a, d, 5n)):
  ordinary = with_code(p, a, d, 0n, Ordinary{}, {==}, ca, cd, Unit{})
  knight = with_code(p, a, d, 1n, Knight{}, {==}, ca, cd, ordinary)
  bishop = with_code(p, a, d, 2n, Bishop{}, {==}, ca, cd, knight)
  rook = with_code(p, a, d, 3n, Rook{}, {==}, ca, cd, bishop)
  with_code(p, a, d, 4n, Queen{}, {==}, ca, cd, rook)

def destinations(+p: C.Position, +a: U32, +n: Nat, +ca: {R.coordinate(a) == True{} : Bool}, +valid: {R.squares(n) == True{} : Bool}) ->
    All(C.clock(p), R.rank(p), E.destinations(p, a, n)):
  match n:
    case 0n: Unit{}
    case 1n++i:
      +d = U32.from_nat(i)
      append(C.clock(p), R.rank(p), E.promotions(p, a, d, 5n), E.destinations(p, a, i),
        promotions(p, a, d, ca, K.and_left(R.coordinate(d), R.squares(i), valid)), destinations(p, a, i, ca, K.and_right(R.coordinate(d), R.squares(i), valid)))

def sources(+p: C.Position, +n: Nat, +valid: {R.squares(n) == True{} : Bool}) -> All(C.clock(p), R.rank(p), E.sources(p, n)):
  match n:
    case 0n: Unit{}
    case 1n++i:
      +a = U32.from_nat(i)
      append(C.clock(p), R.rank(p), E.destinations(p, a, 64n), E.sources(p, i),
        destinations(p, a, 64n, K.and_left(R.coordinate(a), R.squares(i), valid), R.all_squares()), sources(p, i, K.and_right(R.coordinate(a), R.squares(i), valid)))

def steps(+p: C.Position, +n: Nat, valid: {R.squares(n) == True{} : Bool}) -> All(C.clock(p), R.rank(p), E.moves_to(p, n)):
  match p:
    case C.Pos{+b, +w, +r, +ep, +h}: sources(C.Pos{b, w, r, ep, h}, n, valid)

def legal(+p: C.Position) -> All(C.clock(p), R.rank(p), Fast.moves(p, 64n)):
  %Equal.sym(E.Rows, Fast.moves(p, 64n), E.moves_to(p, 64n), Fast.exact(p, 64n)) : All(C.clock(p), R.rank(p), _)
  steps(p, 64n, R.all_squares())
