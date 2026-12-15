import Base
import ../laws/move_rules.bend as C
import ./quiet_move.bend as Q
import ./mapped_board.bend as B
import ./material_weight.bend as W
import ./square_range.bend as R
import ./square_index.bend as Index
import ./board_symmetry.bend as S
import ./three_man_index.bend as I
import ./kvk_move.bend as M
import ./king_safety.bend as K
import ./four_man_index.bend as F
import ./pawn_index.bend as Pawns

# Moving a piece in a decoded position gives the same board as
# relocating the source square in each of the four placements.
def moved(a: U32, b: U32, +s: U32) -> U32:
  C.choose(S.same_index(s, a), b, s)

def overwrite(+t: C.Board, +i: Nat, +x: C.Cell, +y: C.Cell) ->
    {W.set(W.set(t, i, x), i, y) == W.set(t, i, y) : C.Board}:
  match t i:
    case Nil{} _: {==}
    case _ <> _ 0n: {==}
    case +head <> +tail 1n++j:
      Equal.cong(C.Board, C.Board, xs => head <> xs, W.set(W.set(tail, j, x), j, y), W.set(tail, j, y),
        overwrite(tail, j, x, y))

def commute(+t: C.Board, +i: Nat, +j: Nat, +x: C.Cell, +y: C.Cell, diff: {Nat.is_eq(i, j) == False{} : Bool}) ->
    {W.set(W.set(t, i, x), j, y) == W.set(W.set(t, j, y), i, x) : C.Board}:
  match t i j:
    case Nil{} _ _: {==}
    case _ <> _ 0n 0n:
      Empty.absurd({W.set(t, 0n, y) == W.set(t, 0n, x) : C.Board}, M.absurd_bool(Equal.sym(Bool, True{}, False{}, diff)))
    case _ <> _ 0n 1n+_: {==}
    case _ <> _ 1n+_ 0n: {==}
    case +head <> +tail 1n++u 1n++v:
      Equal.cong(C.Board, C.Board, xs => head <> xs, W.set(W.set(tail, u, x), v, y), W.set(W.set(tail, v, y), u, x),
        commute(tail, u, v, x, y, diff))

def blank(n: Nat) -> C.Board: List.replicate(C.Cell, n, C.Vacant{})

def read_blank(+n: Nat, +i: Nat) -> {W.cell(blank(n), i) == C.Vacant{} : C.Cell}:
  match n i:
    case 0n _: {==}
    case 1n+_ 0n: {==}
    case 1n++j 1n++k: read_blank(j, k)

def write_blank(+n: Nat, +i: Nat) -> {W.set(blank(n), i, C.Vacant{}) == blank(n) : C.Board}:
  match n i:
    case 0n _: {==}
    case 1n+_ 0n: {==}
    case 1n++j 1n++k:
      Equal.cong(C.Board, C.Board, xs => C.Vacant{} <> xs, W.set(blank(j), k, C.Vacant{}), blank(j), write_blank(j, k))

def empty(+n: Nat, +a: U32, +b: U32) -> {Q.relocate(blank(n), a, b) == blank(n) : C.Board}:
  %Equal.sym(C.Board, C.put(blank(n), a, C.Vacant{}), blank(n), write_blank(n, U32.to_nat(a))) :
    {C.put(_, b, C.at(blank(n), a)) == blank(n) : C.Board}
  %Equal.sym(C.Cell, C.at(blank(n), a), C.Vacant{}, read_blank(n, U32.to_nat(a))) :
    {C.put(blank(n), b, _) == blank(n) : C.Board}
  write_blank(n, U32.to_nat(b))

def untouched(+t: C.Board, +s: U32, +c: C.Cell, +a: U32, +b: U32,
    src: {S.same_index(s, a) == False{} : Bool}, dst: {S.same_index(s, b) == False{} : Bool}) ->
    {C.put(C.put(C.put(t, s, c), a, C.Vacant{}), b, C.at(t, a)) == C.put(Q.relocate(t, a, b), s, c) : C.Board}:
  +clear = C.put(t, a, C.Vacant{})
  %Equal.sym(C.Board, C.put(C.put(t, s, c), a, C.Vacant{}), C.put(clear, s, c),
    commute(t, U32.to_nat(s), U32.to_nat(a), c, C.Vacant{}, src)) :
    {C.put(_, b, C.at(t, a)) == C.put(Q.relocate(t, a, b), s, c) : C.Board}
  commute(clear, U32.to_nat(s), U32.to_nat(b), c, C.at(t, a), dst)

def source(+t: C.Board, +c: C.Cell, +a: U32, +b: U32) ->
    {C.put(C.put(C.put(t, a, c), a, C.Vacant{}), b, c) == C.put(Q.relocate(t, a, b), b, c) : C.Board}:
  +clear = C.put(t, a, C.Vacant{})
  %Equal.sym(C.Board, C.put(C.put(t, a, c), a, C.Vacant{}), clear, overwrite(t, U32.to_nat(a), c, C.Vacant{})) :
    {C.put(_, b, c) == C.put(Q.relocate(t, a, b), b, c) : C.Board}
  Equal.sym(C.Board, C.put(Q.relocate(t, a, b), b, c), C.put(clear, b, c),
    overwrite(clear, U32.to_nat(b), C.at(t, a), c))

def placed(+t: C.Board, +s: U32, +c: C.Cell, +a: U32, +b: U32, +same: Bool,
    src: {S.same_index(s, a) == same : Bool}, dst: {S.same_index(s, b) == False{} : Bool}) ->
    {C.put(C.put(C.put(t, s, c), a, C.Vacant{}), b, Bool.pick(C.Cell, same, c, C.at(t, a))) ==
     C.put(Q.relocate(t, a, b), C.choose(same, b, s), c) : C.Board}:
  match same:
    case False{}: untouched(t, s, c, a, b, src, dst)
    case True{}:
      +eq = Index.same(s, a, I.clocks_agree(U32.to_nat(s), U32.to_nat(a), src))
      %Equal.sym(U32, s, a, eq) :
        {C.put(C.put(C.put(t, _, c), a, C.Vacant{}), b, c) == C.put(Q.relocate(t, a, b), b, c) : C.Board}
      source(t, c, a, b)

def open(+x: Bool, +w: Bool, +k: C.KindOfMan, +other: C.Cell,
    yes: {C.vacant(Bool.pick(C.Cell, x, C.Man{w, k}, other)) == True{} : Bool}) ->
    {Bool.not(x) && C.vacant(other) == True{} : Bool}:
  match x:
    case True{}: yes
    case False{}: yes

def previous(+t: C.Board, +s: U32, +w: Bool, +k: C.KindOfMan, +b: U32, full: B.Full(t), on: R.inside(s),
    vacancy: {C.vacant(C.at(C.put(t, s, C.Man{w, k}), b)) == True{} : Bool}) ->
    {Bool.not(S.same_index(s, b)) && C.vacant(C.at(t, b)) == True{} : Bool}:
  +c = {C.Man{w, k} : C.Cell}
  +at = Bool.pick(C.Cell, S.same_index(s, b), c, C.at(t, b))
  open(S.same_index(s, b), w, k, C.at(t, b),
    Equal.trans(Bool, C.vacant(at), C.vacant(C.at(C.put(t, s, c), b)), True{},
      Equal.cong(C.Cell, Bool, C.vacant, at, C.at(C.put(t, s, c), b),
        Equal.sym(C.Cell, C.at(C.put(t, s, c), b), at, B.read_at(t, s, b, c, full, on))), vacancy))

def agrees(+a: U32, +b: U32, +s: U32, target: U32) -> Bool:
  U32.is_lt(s, 64) && U32.is_eq(moved(a, b, s), target)

def Transport(+t: C.Board, u: C.Board, a: U32, +b: U32) -> Type:
  {C.vacant(C.at(t, b)) == True{} : Bool} -> {Q.relocate(t, a, b) == u : C.Board}

def lift(+t: C.Board, +u: C.Board, +s: U32, +d: U32, +w: Bool, +k: C.KindOfMan, +a: U32, +b: U32, +full: B.Full(t),
    +ok: {agrees(a, b, s, d) == True{} : Bool}, prev: Transport(t, u, a, b),
    vacancy: {C.vacant(C.at(C.put(t, s, C.Man{w, k}), b)) == True{} : Bool}) ->
    {Q.relocate(C.put(t, s, C.Man{w, k}), a, b) == C.put(u, d, C.Man{w, k}) : C.Board}:
  +c = {C.Man{w, k} : C.Cell}
  +eq = U32.is_eq(moved(a, b, s), d)
  +on = K.and_left(U32.is_lt(s, 64), eq, ok)
  +dest = M.eq_u32(moved(a, b, s), d, K.and_right(U32.is_lt(s, 64), eq, ok))
  +back = previous(t, s, w, k, b, full, on, vacancy)
  +same = S.same_index(s, b)
  +free = C.vacant(C.at(t, b))
  +diff = K.not_true(same, K.and_left(Bool.not(same), free, back))
  %prev(K.and_right(Bool.not(same), free, back)) :
    {Q.relocate(C.put(t, s, c), a, b) == C.put(_, d, c) : C.Board}
  %dest : {Q.relocate(C.put(t, s, c), a, b) == C.put(Q.relocate(t, a, b), _, c) : C.Board}
  %Equal.sym(C.Cell, C.at(C.put(t, s, c), a), Bool.pick(C.Cell, S.same_index(s, a), c, C.at(t, a)), B.read_at(t, s, a, c, full, on)) :
    {C.put(C.put(C.put(t, s, c), a, C.Vacant{}), b, _) == C.put(Q.relocate(t, a, b), moved(a, b, s), c) : C.Board}
  placed(t, s, c, a, b, S.same_index(s, a), {==}, diff)

def kings(+a: U32, +b: U32, +old: U32, +raw: U32) -> Bool:
  agrees(a, b, F.square(old, 1n), F.square(raw, 1n)) && agrees(a, b, F.square(old, 7n), F.square(raw, 7n))

def fits(+a: U32, +b: U32, old: U32, raw: U32, i: U32, j: U32, u: U32, v: U32) -> Bool:
  kings(a, b, old, raw) && agrees(a, b, i, u) && agrees(a, b, j, v)

def slots(raw: U32, i: U32, j: U32, w: Bool, k: C.KindOfMan, v: Bool, l: C.KindOfMan) -> C.Board:
  C.put(C.put(Pawns.kings(raw), i, C.Man{w, k}), j, C.Man{v, l})

def full(+raw: U32) -> B.Full(Pawns.kings(raw)):
  +z = blank(64n)
  +w = F.square(raw, 1n)
  +white = {C.Man{True{}, C.King{}} : C.Cell}
  B.updated(C.put(z, w, white), F.square(raw, 7n), C.Man{False{}, C.King{}}, B.updated(z, w, white, {==}))

def kings_exact(+a: U32, +b: U32, +old: U32, +raw: U32, +ok: {kings(a, b, old, raw) == True{} : Bool}) ->
    Transport(Pawns.kings(old), Pawns.kings(raw), a, b):
  +x = F.square(old, 1n)
  +y = F.square(old, 7n)
  +u = F.square(raw, 1n)
  +v = F.square(raw, 7n)
  +first = agrees(a, b, x, u)
  +second = agrees(a, b, y, v)
  +z = blank(64n)
  +c = {C.Man{True{}, C.King{}} : C.Cell}
  lift(C.put(z, x, c), C.put(z, u, c), y, v, False{}, C.King{}, a, b, B.updated(z, x, c, {==}),
    K.and_right(first, second, ok),
    lift(z, z, x, u, True{}, C.King{}, a, b, {==}, K.and_left(first, second, ok), _ => empty(64n, a, b)))

def slots_exact(+a: U32, +b: U32, +old: U32, +raw: U32, +i: U32, +j: U32, +u: U32, +v: U32,
    +w: Bool, +k: C.KindOfMan, +color: Bool, +l: C.KindOfMan, +ok: {fits(a, b, old, raw, i, j, u, v) == True{} : Bool}) ->
    Transport(slots(old, i, j, w, k, color, l), slots(raw, u, v, w, k, color, l), a, b):
  +ks = kings(a, b, old, raw)
  +first = agrees(a, b, i, u)
  +second = agrees(a, b, j, v)
  +before = K.and_left(ks && first, second, ok)
  +t = Pawns.kings(old)
  +q = Pawns.kings(raw)
  +c = {C.Man{w, k} : C.Cell}
  lift(C.put(t, i, c), C.put(q, u, c), j, v, color, l, a, b, B.updated(t, i, c, full(old)),
    K.and_right(ks && first, second, ok),
    lift(t, q, i, u, w, k, a, b, full(old), K.and_right(ks, first, before),
      kings_exact(a, b, old, raw, K.and_left(ks, first, before))))

def allowed(a: U32, b: U32, z: U32) -> Bool:
  U32.is_eq(z, 0) && Bool.not(Q.two(a, b))

def plain_rule(+t: C.Board, +a: U32, +b: U32, +p: C.Board, +plain: Bool,
    rule: Q.Effect(t, a, b, p, plain, False{}, Q.two(a, b)), yes: {plain == True{} : Bool}) ->
    Q.Effect(t, a, b, p, True{}, False{}, Q.two(a, b)):
  %yes : Q.Effect(t, a, b, p, _, False{}, Q.two(a, b))
  rule

def by_rule(+t: C.Board, +u: C.Board, +a: U32, +b: U32, +p: C.Board, rule: Q.Ordinary(t, a, b, p),
    move: Transport(t, u, a, b)) -> {p == u : C.Board}:
  (free, change) = rule
  Equal.trans(C.Board, p, Q.relocate(t, a, b), u, change, move(free))

def child(+t: C.Board, +u: C.Board, +a: U32, +b: U32, +z: U32, +p: C.Board,
    rule: Q.Effect(t, a, b, p, U32.is_eq(z, 0), False{}, Q.two(a, b)), +on: {allowed(a, b, z) == True{} : Bool},
    move: Transport(t, u, a, b)) -> {p == u : C.Board}:
  +plain = U32.is_eq(z, 0)
  +short = Bool.not(Q.two(a, b))
  by_rule(t, u, a, b, p, Q.ordinary(t, a, b, p,
    plain_rule(t, a, b, p, plain, rule, K.and_left(plain, short, on)), K.and_right(plain, short, on)), move)
