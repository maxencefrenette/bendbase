import Base
import ../laws/move_rules.bend as C
import ../laws/laws.bend as L
import ./table_address.bend as A
import ./table_layout.bend as Plane
import ./pawn_index.bend as I
import ./pawn_cache.bend as B
import ./pawn_graph.bend as D
import ./pawn_layers.bend as Layers
import ./pawn_value.bend as V
import ./pawn_progress.bend as P
import ./four_man_material.bend as M
import ./four_man_graph.bend as Four
import ./three_man_index.bend as Index
import ./three_man_value.bend as Three
import ./three_man_moves_fast.bend as Fast
import ./move_exact.bend as E
import ./material_weight.bend as W
import ./king_safety.bend as K
import ./kvk_move.bend as Move
import ./square_range.bend as Range
import ./board_symmetry.bend as Sym
import ./wdl_trie.bend as T

# A target matters only if a pawn on its fifth rank attacks that square.
# Check this once for the fixed pawns. Even when the slot is shared, the
# directory retains the physical target used to answer en-passant probes.
def fifth(w: Bool, a: U32) -> Bool:
  U32.is_eq(C.rank(a), C.choose(w, 4, 3))

def away(+w: Bool, +a: U32, ep: U32) -> Bool:
  Bool.not(C.attacks_from([], w, C.Pawn{}, a, ep) && fifth(w, a))

def free(c: C.Cell, +a: U32, ep: U32) -> Bool:
  match c:
    case C.Man{w, C.Pawn{}}: away(w, a, ep)
    case _: True{}

def fixed(w: Bool, a: U32, ep: U32) -> Bool:
  free(C.Man{w, C.Pawn{}}, P.offset(U32.to_nat(a), 0), ep)

def inert(layout: Plane.Layout, +ep: U32) -> Bool:
  match layout:
    case Plane.Layout{_, Plane.FixedPawns{I.Solo{w, a}}}: fixed(w, a, ep)
    case Plane.Layout{_, Plane.FixedPawns{I.WithPiece{w, a, _, _}}}: fixed(w, a, ep)
    case Plane.Layout{_, Plane.FixedPawns{I.WithPawn{w, a, v, b}}}: fixed(w, a, ep) && fixed(v, b, ep)
    case Plane.Layout{_, Plane.Grouped{_, _}}: False{}

def quiet(b: C.Board, +i: U32, +ep: U32) -> Bool:
  match b:
    case Nil{}: True{}
    case c <> tail: free(c, i, ep) && quiet(tail, U32.inc(i), ep)

def set(+b: C.Board, +n: Nat, +c: C.Cell, +i: U32, +ep: U32, +ok: {quiet(b, i, ep) == True{} : Bool},
        allowed: {free(c, P.offset(n, i), ep) == True{} : Bool}) -> {quiet(W.set(b, n, c), i, ep) == True{} : Bool}:
  match b n:
    case Nil{} _: {==}
    case +x <> +xs 0n:
      +rest = quiet(xs, U32.inc(i), ep)
      Range.holds(free(c, i, ep), rest, allowed, K.and_right(free(x, i, ep), rest, ok))
    case +x <> +xs 1n++j:
      +head = free(x, i, ep)
      +rest = quiet(xs, U32.inc(i), ep)
      Range.holds(head, quiet(W.set(xs, j, c), U32.inc(i), ep), K.and_left(head, rest, ok),
        set(xs, j, c, U32.inc(i), ep, K.and_right(head, rest, ok), allowed))

def at(+b: C.Board, +n: Nat, +i: U32, +ep: U32, +ok: {quiet(b, i, ep) == True{} : Bool}) ->
    {free(W.cell(b, n), P.offset(n, i), ep) == True{} : Bool}:
  match b n:
    case Nil{} _: {==}
    case +x <> +xs 0n: K.and_left(free(x, i, ep), quiet(xs, U32.inc(i), ep), ok)
    case +x <> +xs 1n++j: at(xs, j, U32.inc(i), ep, K.and_right(free(x, i, ep), quiet(xs, U32.inc(i), ep), ok))

def pawn(+b: C.Board, +w: Bool, +a: U32, +ep: U32, ok: {quiet(b, 0, ep) == True{} : Bool}, yes: {fixed(w, a, ep) == True{} : Bool}) ->
    {quiet(C.put(b, a, C.Man{w, C.Pawn{}}), 0, ep) == True{} : Bool}:
  set(b, U32.to_nat(a), C.Man{w, C.Pawn{}}, 0, ep, ok, yes)

def officer(+w: Bool, +k: M.Piece, +a: U32, +ep: U32) -> {free(C.Man{w, M.kind(k)}, a, ep) == True{} : Bool}:
  match k:
    case M.Queen{}: {==}
    case M.Rook{}: {==}
    case M.Knight{}: {==}
    case M.Bishop{}: {==}

def king(+b: C.Board, +w: Bool, +a: U32, +ep: U32, ok: {quiet(b, 0, ep) == True{} : Bool}) ->
    {quiet(C.put(b, a, C.Man{w, C.King{}}), 0, ep) == True{} : Bool}:
  set(b, U32.to_nat(a), C.Man{w, C.King{}}, 0, ep, ok, {==})

def kings(+k: U32, +ep: U32) -> {quiet(I.kings(k), 0, ep) == True{} : Bool}:
  +empty = List.replicate(C.Cell, 64n, C.Vacant{})
  +a = U32.and(U32.shrn(k, 1n), 63)
  king(C.put(empty, a, C.Man{True{}, C.King{}}), False{}, U32.and(U32.shrn(k, 7n), 63), ep, king(empty, True{}, a, ep, {==}))

def board(+layout: Plane.Layout, +k: A.Key, +ep: U32, +ok: {inert(layout, ep) == True{} : Bool}) ->
    {quiet(Plane.extras(layout, I.kings(A.low(k)), k), 0, ep) == True{} : Bool}:
  match layout:
    case Plane.Layout{_, Plane.FixedPawns{I.Solo{+w, +a}}}: pawn(I.kings(A.low(k)), w, a, ep, kings(A.low(k), ep), ok)
    case Plane.Layout{_, Plane.FixedPawns{I.WithPiece{+w, +a, +v, +m}}}:
      +b = I.kings(A.low(k))
      +s = U32.and(U32.shrn(A.low(k), 13n), 63)
      set(C.put(b, a, C.Man{w, C.Pawn{}}), U32.to_nat(s), C.Man{v, M.kind(m)}, 0, ep,
        pawn(b, w, a, ep, kings(A.low(k), ep), ok), officer(v, m, P.offset(U32.to_nat(s), 0), ep))
    case Plane.Layout{_, Plane.FixedPawns{I.WithPawn{+w, +a, +v, +d}}}:
      +b = I.kings(A.low(k))
      +x = fixed(w, a, ep)
      +y = fixed(v, d, ep)
      pawn(C.put(b, a, C.Man{w, C.Pawn{}}), v, d, ep, pawn(b, w, a, ep, kings(A.low(k), ep), K.and_left(x, y, ok)), K.and_right(x, y, ok))
    case Plane.Layout{_, Plane.Grouped{_, _}}:
      Empty.absurd({quiet(Plane.extras(layout, I.kings(A.low(k)), k), 0, ep) == True{} : Bool}, Move.absurd_bool(ok))

def share(+layout: Plane.Layout, ep: U32) -> Bool:
  inert(layout, 64) && inert(layout, ep)

def safe(+b: C.Board, ep: U32) -> Bool:
  quiet(b, 0, 64) && quiet(b, 0, ep)

def both(+s: Plane.Layout, +a: A.Key, +ep: U32, +ok: {share(s, ep) == True{} : Bool}) ->
    {safe(Plane.extras(s, I.kings(A.low(a)), a), ep) == True{} : Bool}:
  +b = Plane.extras(s, I.kings(A.low(a)), a)
  +x = inert(s, 64)
  +y = inert(s, ep)
  Range.holds(quiet(b, 0, 64), quiet(b, 0, ep), board(s, a, 64, K.and_left(x, y, ok)), board(s, a, ep, K.and_right(x, y, ok)))

def neutral(+c: C.Cell, +a: U32, ep: U32) -> Bool: free(c, a, 64) && free(c, a, ep)

def excluded(+hit: Bool, +w: Bool, +a: U32, +b: U32, +ep: U32, eq: {U32.is_eq(b, ep) == hit : Bool}, off: {away(w, a, ep) == True{} : Bool}) ->
    {Bool.not(hit && (C.attacks_from([], w, C.Pawn{}, a, b) && fifth(w, a))) == True{} : Bool}:
  match hit:
    case False{}: {==}
    case True{}:
      %Equal.sym(U32, b, ep, Move.eq_u32(b, ep, eq)) : {away(w, a, _) == True{} : Bool}
      off

def reduce(+hit: Bool, +attack: Bool, +rank: Bool, +taken: Bool, +enemy: Bool, no: {Bool.not(hit && (attack && rank)) == True{} : Bool}) ->
    {attack && (taken || (hit && rank && enemy)) == attack && (taken || False{}) : Bool}:
  match hit attack rank:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: Empty.absurd({taken || enemy == taken || False{} : Bool}, Move.absurd_bool(no))

def capture(+board: C.Board, +w: Bool, +a: U32, +b: U32, +ep: U32) -> Bool:
  C.attacks_from(board, w, C.Pawn{}, a, b) && (Bool.not(C.vacant(C.at(board, b))) ||
    (U32.is_eq(b, ep) && fifth(w, a) && C.owns(~C.is_pawn, Bool.not(w), C.at(board, C.beside(a, b)))))

def ordinary(+board: C.Board, +w: Bool, +a: U32, +b: U32, +ep: U32, off: {away(w, a, ep) == True{} : Bool}) ->
    {capture(board, w, a, b, ep) == C.attacks_from(board, w, C.Pawn{}, a, b) && (Bool.not(C.vacant(C.at(board, b))) || False{}) : Bool}:
  +hit = U32.is_eq(b, ep)
  reduce(hit, C.attacks_from(board, w, C.Pawn{}, a, b), fifth(w, a), Bool.not(C.vacant(C.at(board, b))),
    C.owns(~C.is_pawn, Bool.not(w), C.at(board, C.beside(a, b))), excluded(hit, w, a, b, ep, {==}, off))

def step(+board: C.Board, +w: Bool, +a: U32, +b: U32, +ep: U32, +ok: {neutral(C.Man{w, C.Pawn{}}, a, ep) == True{} : Bool}) ->
    {C.pawn_step(board, w, 64, a, b) == C.pawn_step(board, w, ep, a, b) : Bool}:
  +push = U32.is_eq(C.file(a), C.file(b)) && C.vacant(C.at(board, b)) &&
    (C.advance(w, a, b, 1) || (U32.is_eq(C.rank(a), C.choose(w, 1, 6)) && C.advance(w, a, b, 2) && C.clear(board, 0, a, b)))
  +x = away(w, a, 64)
  +y = away(w, a, ep)
  %Equal.sym(Bool, capture(board, w, a, b, 64), C.attacks_from(board, w, C.Pawn{}, a, b) && (Bool.not(C.vacant(C.at(board, b))) || False{}),
    ordinary(board, w, a, b, 64, K.and_left(x, y, ok))) : {push || _ == C.pawn_step(board, w, ep, a, b) : Bool}
  %Equal.sym(Bool, capture(board, w, a, b, ep), C.attacks_from(board, w, C.Pawn{}, a, b) && (Bool.not(C.vacant(C.at(board, b))) || False{}),
    ordinary(board, w, a, b, ep, K.and_right(x, y, ok))) :
    {push || (C.attacks_from(board, w, C.Pawn{}, a, b) && (Bool.not(C.vacant(C.at(board, b))) || False{})) == push || _ : Bool}
  {==}

def geometry(+b: C.Board, +w: Bool, +r: U32, +ep: U32, +a: U32, +d: U32, +z: U32, +k: C.KindOfMan,
             ok: {neutral(C.Man{w, k}, a, ep) == True{} : Bool}) ->
    {C.geometry(b, r, w, 64, a, d, z, k) == C.geometry(b, r, w, ep, a, d, z, k) : Bool}:
  match k:
    case C.Pawn{}:
      +last = U32.is_eq(C.rank(d), C.choose(w, 7, 0))
      +promo = Bool.not(Bool.xor(last, U32.is_ne(z, 0))) && U32.is_le(z, 4)
      Equal.cong(Bool, Bool, t => promo && t, C.pawn_step(b, w, 64, a, d), C.pawn_step(b, w, ep, a, d), step(b, w, a, d, ep, ok))
    case C.King{}: {==}
    case C.Queen{}: {==}
    case C.Rook{}: {==}
    case C.Bishop{}: {==}
    case C.Knight{}: {==}

def allowed(+ours: Bool, +b: C.Board, +w: Bool, +r: U32, +ep: U32, +a: U32, +d: U32, +z: U32, +v: Bool, +k: C.KindOfMan,
            same: {Sym.same(w, v) == ours : Bool}, ok: {neutral(C.Man{v, k}, a, ep) == True{} : Bool}) ->
    {ours && C.target_ok(w, C.at(b, d)) && C.geometry(b, r, w, 64, a, d, z, k) ==
     ours && C.target_ok(w, C.at(b, d)) && C.geometry(b, r, w, ep, a, d, z, k) : Bool}:
  match ours:
    case False{}: {==}
    case True{}:
      %Equal.sym(Bool, w, v, Sym.agree(w, v, same)) :
        {C.target_ok(w, C.at(b, d)) && C.geometry(b, r, _, 64, a, d, z, k) ==
         C.target_ok(w, C.at(b, d)) && C.geometry(b, r, _, ep, a, d, z, k) : Bool}
      Equal.cong(Bool, Bool, t => C.target_ok(w, C.at(b, d)) && t, C.geometry(b, r, v, 64, a, d, z, k), C.geometry(b, r, v, ep, a, d, z, k),
        geometry(b, v, r, ep, a, d, z, k, ok))

def candidate(+board: C.Board, +w: Bool, +r: U32, +ep: U32, +a: U32, +b: U32, +z: U32, +c: C.Cell, ok: {neutral(c, a, ep) == True{} : Bool}) ->
    {C.candidate(board, w, r, 64, 0n, a, b, z, c) == C.candidate(board, w, r, ep, 0n, a, b, z, c) : E.Rows}:
  match c:
    case C.Vacant{}: {==}
    case C.Man{+v, +k}:
      +ours = Sym.same(w, v)
      +pre = ours && C.target_ok(w, C.at(board, b))
      +safe = C.king_safe(64n, C.after_piece(board, w, k, a, b, z), w)
      +m = C.result(board, w, r, 0n, a, b, z, k)
      Equal.cong(Bool, E.Rows, t => C.accept(t && safe, m), pre && C.geometry(board, r, w, 64, a, b, z, k),
        pre && C.geometry(board, r, w, ep, a, b, z, k), allowed(ours, board, w, r, ep, a, b, z, v, k, {==}, ok))

def on_board(+on: Bool, +b: C.Board, +w: Bool, +r: U32, +ep: U32, +a: U32, +d: U32, +z: U32, ok: {neutral(C.at(b, a), a, ep) == True{} : Bool}) ->
    {C.on_board(on, b, w, r, 64, 0n, a, d, z) == C.on_board(on, b, w, r, ep, 0n, a, d, z) : E.Rows}:
  match on:
    case False{}: {==}
    case True{}: candidate(b, w, r, ep, a, d, z, C.at(b, a), ok)

def position(b: C.Board, w: Bool, r: U32, ep: U32) -> C.Position:
  C.Pos{b, w, r, ep, 0n}

def promotions(+n: Nat, +b: C.Board, +w: Bool, +r: U32, +ep: U32, +a: U32, +d: U32, +ok: {neutral(C.at(b, a), a, ep) == True{} : Bool}) ->
    {E.promotions(position(b, w, r, 64), a, d, n) == E.promotions(position(b, w, r, ep), a, d, n) : E.Rows}:
  match n:
    case 0n: {==}
    case 1n++j:
      +p = position(b, w, r, 64)
      +q = position(b, w, r, ep)
      +m = {C.Step{a, d, U32.from_nat(j)} : C.Move}
      Fast.join(C.reference(p, m), C.reference(q, m), E.promotions(p, a, d, j), E.promotions(q, a, d, j),
        on_board(U32.is_lt(a, 64) && U32.is_lt(d, 64), b, w, r, ep, a, d, U32.from_nat(j), ok), promotions(j, b, w, r, ep, a, d, ok))

def destinations(+n: Nat, +b: C.Board, +w: Bool, +r: U32, +ep: U32, +a: U32, +ok: {neutral(C.at(b, a), a, ep) == True{} : Bool}) ->
    {E.destinations(position(b, w, r, 64), a, n) == E.destinations(position(b, w, r, ep), a, n) : E.Rows}:
  match n:
    case 0n: {==}
    case 1n++j:
      +p = position(b, w, r, 64)
      +q = position(b, w, r, ep)
      +d = U32.from_nat(j)
      Fast.join(E.promotions(p, a, d, 5n), E.promotions(q, a, d, 5n), E.destinations(p, a, j), E.destinations(q, a, j),
        promotions(5n, b, w, r, ep, a, d, ok), destinations(j, b, w, r, ep, a, ok))

def origin(+b: C.Board, +a: U32, +ep: U32, ok: {quiet(b, 0, ep) == True{} : Bool}, square: {P.coordinate(a) == True{} : Bool}) ->
    {free(C.at(b, a), a, ep) == True{} : Bool}:
  %P.located(a, square) : {free(C.at(b, a), _, ep) == True{} : Bool}
  at(b, U32.to_nat(a), 0, ep, ok)

def source(+b: C.Board, +a: U32, +ep: U32, +ok: {safe(b, ep) == True{} : Bool}, +square: {P.coordinate(a) == True{} : Bool}) ->
    {neutral(C.at(b, a), a, ep) == True{} : Bool}:
  +x = quiet(b, 0, 64)
  +y = quiet(b, 0, ep)
  Range.holds(free(C.at(b, a), a, 64), free(C.at(b, a), a, ep), origin(b, a, 64, K.and_left(x, y, ok), square), origin(b, a, ep, K.and_right(x, y, ok), square))

def joined(+n: Nat, +p: C.Position, +q: C.Position,
           head: {E.destinations(p, U32.from_nat(n), 64n) == E.destinations(q, U32.from_nat(n), 64n) : E.Rows},
           tail: {E.sources(p, n) == E.sources(q, n) : E.Rows}) -> {E.sources(p, 1n+n) == E.sources(q, 1n+n) : E.Rows}:
  +a = U32.from_nat(n)
  Fast.join(E.destinations(p, a, 64n), E.destinations(q, a, 64n), E.sources(p, n), E.sources(q, n), head, tail)

def sources(+n: Nat, +b: C.Board, +w: Bool, +r: U32, +ep: U32, +ok: {safe(b, ep) == True{} : Bool}, +valid: {P.squares(n) == True{} : Bool}) ->
    {E.sources(position(b, w, r, 64), n) == E.sources(position(b, w, r, ep), n) : E.Rows}:
  match n:
    case 0n: {==}
    case 1n++j:
      +p = position(b, w, r, 64)
      +q = position(b, w, r, ep)
      +a = U32.from_nat(j)
      +head = P.coordinate(a)
      +rest = P.squares(j)
      joined(j, p, q,
        destinations(64n, b, w, r, ep, a, source(b, a, ep, ok, K.and_left(head, rest, valid))),
        sources(j, b, w, r, ep, ok, K.and_right(head, rest, valid)))

def enumerated(+n: Nat, +b: C.Board, +w: Bool, +r: U32, +ep: U32, ok: {safe(b, ep) == True{} : Bool}, valid: {P.squares(n) == True{} : Bool}) ->
    {E.moves_to(position(b, w, r, 64), n) == E.moves_to(position(b, w, r, ep), n) : E.Rows}:
  sources(n, b, w, r, ep, ok, valid)

def reference(+p: C.Position) -> {Three.moves(p) == E.moves_to(p, 64n) : E.Rows}:
  Fast.reference(p)

def moves(+b: C.Board, +w: Bool, +r: U32, +ep: U32, ok: {safe(b, ep) == True{} : Bool}) ->
    {Three.moves(position(b, w, r, 64)) == Three.moves(position(b, w, r, ep)) : E.Rows}:
  +p = position(b, w, r, 64)
  +q = position(b, w, r, ep)
  %Equal.sym(E.Rows, Three.moves(p), E.moves_to(p, 64n), reference(p)) : {_ == Three.moves(q) : E.Rows}
  %Equal.sym(E.Rows, Three.moves(q), E.moves_to(q, 64n), reference(q)) : {E.moves_to(p, 64n) == _ : E.Rows}
  enumerated(64n, b, w, r, ep, ok, P.all_squares())

def selected(+live: Bool, +p: C.Position, +q: C.Position, +xs: E.Rows, end: {Three.terminal(p) == Three.terminal(q) : L.WDL}) ->
    {Three.select(live, p, u => D.best(xs, L.Loss{})) == Three.select(live, q, u => D.best(xs, L.Loss{})) : L.WDL}:
  match live:
    case False{}: end
    case True{}: {==}

def terminal(+p: C.Position, +q: C.Position, same: {Three.moves(p) == Three.moves(q) : E.Rows}, time: {C.clock(p) == C.clock(q) : Nat},
             check: {L.in_check(p) == L.in_check(q) : Bool}) ->
    {Three.terminal(p) == Three.terminal(q) : L.WDL}:
  %time : {Three.terminal(p) == Three.terminal_value(Nat.is_lt(_, 100n), L.in_check(q) && L.no_moves(Three.moves(q))) : L.WDL}
  %check : {Three.terminal(p) == Three.terminal_value(Nat.is_lt(C.clock(p), 100n), _ && L.no_moves(Three.moves(q))) : L.WDL}
  %same : {Three.terminal(p) == Three.terminal_value(Nat.is_lt(C.clock(p), 100n), L.in_check(p) && L.no_moves(_)) : L.WDL}
  {==}

def play(+p: C.Position, +q: C.Position, +same: {Three.moves(p) == Three.moves(q) : E.Rows}, time: {C.clock(p) == C.clock(q) : Nat},
         check: {L.in_check(p) == L.in_check(q) : Bool}) ->
    {Three.select(Bool.not(L.no_moves(Three.moves(p))), p, u => D.best(Three.moves(p), L.Loss{})) ==
     Three.select(Bool.not(L.no_moves(Three.moves(q))), q, u => D.best(Three.moves(q), L.Loss{})) : L.WDL}:
  +xs = Three.moves(p)
  %same : {Three.select(Bool.not(L.no_moves(xs)), p, u => D.best(xs, L.Loss{})) ==
    Three.select(Bool.not(L.no_moves(_)), q, u => D.best(_, L.Loss{})) : L.WDL}
  selected(Bool.not(L.no_moves(xs)), p, q, xs, terminal(p, q, same, time, check))

def value(+b: C.Board, +w: Bool, +r: U32, +ep: U32, ok: {safe(b, ep) == True{} : Bool}, +big: {V.legacy(W.board(b)) == False{} : Bool}) ->
    {V.value(position(b, w, r, 64)) == V.value(position(b, w, r, ep)) : L.WDL}:
  +p = position(b, w, r, 64)
  +q = position(b, w, r, ep)
  %Equal.sym(L.WDL, V.value(p), Three.select(Bool.not(L.no_moves(Three.moves(p))), p, u => D.best(Three.moves(p), L.Loss{})), Layers.expanded(p, big, {==})) :
    {_ == V.value(q) : L.WDL}
  %Equal.sym(L.WDL, V.value(q), Three.select(Bool.not(L.no_moves(Three.moves(q))), q, u => D.best(Three.moves(q), L.Loss{})), Layers.expanded(q, big, {==})) :
    {Three.select(Bool.not(L.no_moves(Three.moves(p))), p, u => D.best(Three.moves(p), L.Loss{})) == _ : L.WDL}
  play(p, q, moves(b, w, r, ep, ok), {==}, {==})

def slot(+on: Bool, +s: Plane.Layout, +k: A.Key, +ep: U32, ok: {share(s, ep) == True{} : Bool}, +eq: {Plane.enabled(s, k) == on : Bool}) ->
    {B.slot(s, 64, 0n, k) == B.slot(s, ep, 0n, k) : L.WDL}:
  match on:
    case False{}:
      %Equal.sym(Bool, Plane.enabled(s, k), False{}, eq) :
        {Four.stored(_, u => V.value(Plane.position(s, k, 64, 0n))) == Four.stored(_, u => V.value(Plane.position(s, k, ep, 0n))) : L.WDL}
      {==}
    case True{}:
      +a = Plane.board_key(s, k)
      +b = Plane.extras(s, I.kings(A.low(a)), a)
      %Equal.sym(L.WDL, B.slot(s, 64, 0n, k), V.value(Plane.position(s, k, 64, 0n)), B.active(s, 64, 0n, k, eq)) :
        {_ == B.slot(s, ep, 0n, k) : L.WDL}
      %Equal.sym(L.WDL, B.slot(s, ep, 0n, k), V.value(Plane.position(s, k, ep, 0n)), B.active(s, ep, 0n, k, eq)) :
        {V.value(Plane.position(s, k, 64, 0n)) == _ : L.WDL}
      value(b, Index.bit(A.low(a), 1), Plane.rights(s, k), ep, both(s, a, ep, ok), Layers.large(s, k, ep, 0n, eq))

def shared(+n: Nat, +bit: A.Key, +k: A.Key, +s: Plane.Layout, +ep: U32, +t: T.Table, +ok: {share(s, ep) == True{} : Bool},
           valid: T.Good(B.slot(s, 64, 0n), n, bit, k, t)) -> T.Good(B.slot(s, ep, 0n), n, bit, k, t):
  match n:
    case 0n:
      %slot(Plane.enabled(s, k), s, k, ep, ok, {==}) : {t == T.Uniform{_} : T.Table}
      valid
    case 1n++j:
      (left, right) = valid
      (shared(j, A.double(bit), k, s, ep, T.child(False{}, t), ok, left),
       shared(j, A.double(bit), A.combine(k, bit), s, ep, T.child(True{}, t), ok, right))

def valid(+w: Nat, +s: Plane.Layout, +ep: U32, +t: T.Table, ok: {share(s, ep) == True{} : Bool}, base: B.Valid(w, s, 64, 0n, t)) ->
    B.Valid(w, s, ep, 0n, t):
  shared(w, A.one(), A.zero(), s, ep, t, ok, base)
