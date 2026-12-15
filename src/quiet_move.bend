import Base
import ../laws/move_rules.bend as C
import ./board_symmetry.bend as S
import ./king_safety.bend as K
import ./kvk_move.bend as M
import ./move_exact.bend as E
import ./three_man_moves_fast.bend as F
import ./sparse_moves.bend as P

# No capture or pawn move, and no two-file displacement (castling).
# In this subset the entire board effect is a single relocation.
def two(a: U32, b: U32) -> Bool: U32.is_eq(C.delta(C.file(a), C.file(b)), 2)

def relocate(+t: C.Board, +a: U32, b: U32) -> C.Board:
  C.put(C.put(t, a, C.Vacant{}), b, C.at(t, a))

def Ordinary(+t: C.Board, +a: U32, +b: U32, p: C.Board) -> Data:
  Sigma<&2, &2, {C.vacant(C.at(t, b)) == True{} : Bool}, _ => {p == relocate(t, a, b) : C.Board}>

def Effect(t: C.Board, a: U32, b: U32, p: C.Board, plain: Bool, zero: Bool, wide: Bool) -> Data:
  match plain zero wide:
    case True{} False{} False{}: Ordinary(t, a, b, p)
    case True{} False{} True{}: Unit
    case True{} True{} _: Unit
    case False{} _ _: Unit

def Rule(t: C.Board, row: C.MoveResult) -> Data:
  match row:
    case C.Played{C.Step{+a, +b, z}, p, zero}: Effect(t, a, b, C.board(p), U32.is_eq(z, 0), zero, two(a, b))

def All(+t: C.Board, rows: E.Rows) -> Data:
  match rows:
    case Nil{}: Unit
    case head <> tail: Sigma<&2, &2, Rule(t, head), _ => All(t, tail)>

def ordinary(+t: C.Board, +a: U32, +b: U32, +p: C.Board, rule: Effect(t, a, b, p, True{}, False{}, two(a, b)),
    ok: {Bool.not(two(a, b)) == True{} : Bool}) -> Ordinary(t, a, b, p):
  %K.not_true(two(a, b), ok) : Effect(t, a, b, p, True{}, False{}, _)
  rule

def empty(+x: Bool, eq: {Bool.not(x) == False{} : Bool}) -> {x == True{} : Bool}:
  match x:
    case False{}: Equal.sym(Bool, True{}, False{}, eq)
    case True{}: {==}

def moved(+t: C.Board, +a: U32, +b: U32, +w: Bool, +k: C.KindOfMan,
    at: {C.at(t, a) == C.Man{w, k} : C.Cell}, np: {C.is_pawn(k) == False{} : Bool},
    short: {two(a, b) == False{} : Bool}) ->
    {C.after_piece(t, w, k, a, b, 0) == relocate(t, a, b) : C.Board}:
  +placed = C.put(C.put(t, a, C.Vacant{}), b, C.Man{w, k})
  +ep = C.is_pawn(k) && U32.is_ne(C.file(a), C.file(b)) && C.vacant(C.at(t, b))
  %Equal.sym(Bool, two(a, b), False{}, short) :
    {C.special_squares(placed, w, a, b, C.is_king(k) && _, ep) == relocate(t, a, b) : C.Board}
  %Equal.sym(Bool, C.is_king(k) && False{}, False{}, M.and_false(C.is_king(k))) :
    {C.special_squares(placed, w, a, b, _, ep) == relocate(t, a, b) : C.Board}
  %Equal.sym(Bool, C.is_pawn(k), False{}, np) :
    {C.special_squares(placed, w, a, b, False{}, _ && U32.is_ne(C.file(a), C.file(b)) && C.vacant(C.at(t, b))) == relocate(t, a, b) : C.Board}
  %Equal.sym(C.Cell, C.at(t, a), C.Man{w, k}, at) : {placed == C.put(C.put(t, a, C.Vacant{}), b, _) : C.Board}
  {==}

def facts(+t: C.Board, +a: U32, +b: U32, +w: Bool, +k: C.KindOfMan,
    +z: U32, +plain: Bool, +zero: Bool, +wide: Bool, eq: {U32.is_eq(z, 0) == plain : Bool}, at: {C.at(t, a) == C.Man{w, k} : C.Cell},
    +clock: {C.is_pawn(k) || Bool.not(C.vacant(C.at(t, b))) == zero : Bool}, width: {two(a, b) == wide : Bool}) ->
    Effect(t, a, b, C.after_piece(t, w, k, a, b, z), plain, zero, wide):
  match plain zero wide:
    case True{} False{} False{}:
      +pawn = C.is_pawn(k)
      +dest = C.vacant(C.at(t, b))
      %Equal.sym(U32, z, 0, M.eq_u32(z, 0, eq)) : Ordinary(t, a, b, C.after_piece(t, w, k, a, b, _))
      (empty(dest, K.or_right(pawn, Bool.not(dest), clock)),
        moved(t, a, b, w, k, at, K.or_left(pawn, Bool.not(dest), clock), width))
    case True{} False{} True{}: Unit{}
    case True{} True{} _: Unit{}
    case False{} _ _: Unit{}

def accepted(+t: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +z: U32,
    +color: Bool, +k: C.KindOfMan, +on: Bool, at: {C.at(t, a) == C.Man{color, k} : C.Cell},
    yes: {C.permitted(t, w, r, ep, a, b, z, color, k) == on : Bool}) ->
    All(t, C.accept(on, C.result(t, w, r, h, a, b, z, k))):
  match on:
    case False{}: Unit{}
    case True{}:
      +side = S.same(w, color)
      +target = C.target_ok(w, C.at(t, b))
      +geo = C.geometry(t, r, w, ep, a, b, z, k)
      +safe = C.king_safe(64n, C.after_piece(t, w, k, a, b, z), w)
      +first = K.and_left(side && target && geo, safe, yes)
      +owner = S.agree(w, color, K.and_left(side, target, K.and_left(side && target, geo, first)))
      +piece = Equal.trans(C.Cell, C.at(t, a), C.Man{color, k}, C.Man{w, k}, at,
        Equal.cong(Bool, C.Cell, u => C.Man{u, k}, color, w, Equal.sym(Bool, w, color, owner)))
      +zero = C.is_pawn(k) || Bool.not(C.vacant(C.at(t, b)))
      (facts(t, a, b, w, k, z, U32.is_eq(z, 0), zero, two(a, b), {==}, piece, {==}, {==}), Unit{})

def candidate(+t: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +z: U32,
    +cell: C.Cell, at: {C.at(t, a) == cell : C.Cell}) ->
    All(t, C.candidate(t, w, r, ep, h, a, b, z, cell)):
  match cell:
    case C.Vacant{}: Unit{}
    case C.Man{+color, +k}:
      accepted(t, w, r, ep, h, a, b, z, color, k, C.permitted(t, w, r, ep, a, b, z, color, k), at, {==})

def bounds(+t: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +z: U32, +on: Bool) ->
    All(t, C.on_board(on, t, w, r, ep, h, a, b, z)):
  match on:
    case False{}: Unit{}
    case True{}: candidate(t, w, r, ep, h, a, b, z, C.at(t, a), {==})

def reference(+p: C.Position, +a: U32, +b: U32, +z: U32) ->
    All(C.board(p), C.reference(p, C.Step{a, b, z})):
  match p:
    case C.Pos{+t, +w, +r, +ep, +h}: bounds(t, w, r, ep, h, a, b, z, U32.is_lt(a, 64) && U32.is_lt(b, 64))

def joined(+t: C.Board, +xs: E.Rows, +ys: E.Rows, left: All(t, xs), right: All(t, ys)) ->
    All(t, E.append(xs, ys)):
  match xs:
    case Nil{}: right
    case _ <> +tail:
      (first, rest) = left
      (first, joined(t, tail, ys, rest, right))

def promotions(+p: C.Position, +a: U32, +b: U32, +n: Nat) -> All(C.board(p), E.promotions(p, a, b, n)):
  match n:
    case 0n: Unit{}
    case 1n++j:
      +z = U32.from_nat(j)
      joined(C.board(p), C.reference(p, C.Step{a, b, z}), E.promotions(p, a, b, j),
        reference(p, a, b, z), promotions(p, a, b, j))

def destinations(+p: C.Position, +a: U32, +n: Nat) -> All(C.board(p), E.destinations(p, a, n)):
  match n:
    case 0n: Unit{}
    case 1n++j:
      +b = U32.from_nat(j)
      joined(C.board(p), E.promotions(p, a, b, 5n), E.destinations(p, a, j),
        promotions(p, a, b, 5n), destinations(p, a, j))

def sources(+p: C.Position, +n: Nat) -> All(C.board(p), E.sources(p, n)):
  match n:
    case 0n: Unit{}
    case 1n++j:
      +a = U32.from_nat(j)
      joined(C.board(p), E.destinations(p, a, 64n), E.sources(p, j),
        destinations(p, a, 64n), sources(p, j))

def moves(+p: C.Position, +n: Nat) -> All(C.board(p), E.moves_to(p, n)):
  match p:
    case C.Pos{_, _, _, _, _}: sources(p, n)

def rows(+p: P.Position) -> All(C.board(P.expand(p)), P.dense(P.rows(p))):
  +q = P.expand(p)
  %Equal.sym(E.Rows, P.dense(P.rows(p)), F.all_moves(q), P.rows_exact(p)) : All(C.board(q), _)
  %Equal.sym(E.Rows, F.all_moves(q), E.moves_to(q, 64n), F.reference(q)) : All(C.board(q), _)
  moves(q, 64n)
