import Base
import ./square_rank.bend as Fast
import ../laws/move_rules.bend as C
import ./material_weight.bend as W
import ./king_safety.bend as K
import ./square_range.bend as Range
import ./kvk_move.bend as Move

# Each pawn contributes a positive distance that decreases on every advance.
# Non-pawns contribute only to the material term in measure.
def distance(w: Bool, r: U32) -> Nat:
  match w:
    case True{}: 1n+Nat.sub(9n, U32.to_nat(r))
    case False{}: 1n+U32.to_nat(r)

def cost(s: U32, c: C.Cell) -> Nat:
  match c:
    case C.Man{w, C.Pawn{}}: distance(w, C.rank(s))
    case _: 0n

def travel(b: C.Board, +s: U32) -> Nat:
  match b:
    case Nil{}: 0n
    case c <> tail: Nat.add(cost(s, c), travel(tail, U32.inc(s)))

def measure(+b: C.Board) -> Nat:
  Nat.add(W.board(b), travel(b, 0))

def rank(p: C.Position) -> Nat:
  match p:
    case C.Pos{b, _, _, _, _}: measure(b)

def offset(i: Nat, s: U32) -> U32:
  match i:
    case 0n: s
    case 1n+j: offset(j, U32.inc(s))

def add_le(+a: Nat, +b: Nat, +c: Nat, +d: Nat, ab: W.Le(a, b), cd: W.Le(c, d)) -> W.Le(Nat.add(a, c), Nat.add(b, d)):
  %W.commute(d, b) : W.Le(Nat.add(a, c), _)
  W.trans(Nat.add(a, c), Nat.add(d, a), Nat.add(d, b),
    W.upper(Nat.add(a, c), Nat.add(a, d), Nat.add(d, a), W.commute(a, d), W.plus_le(a, c, d, cd)), W.plus_le(d, a, b, ab))

def write(+b: C.Board, +s: U32, +i: Nat, +c: C.Cell) ->
    W.Le(Nat.add(cost(offset(i, s), W.cell(b, i)), travel(W.set(b, i, c), s)), Nat.add(cost(offset(i, s), c), travel(b, s))):
  match b i:
    case Nil{} _: Unit{}
    case +h <> +t 0n:
      +a = cost(s, h)
      +v = cost(s, c)
      +n = travel(t, U32.inc(s))
      W.upper(Nat.add(a, Nat.add(v, n)), Nat.add(a, Nat.add(v, n)), Nat.add(v, Nat.add(a, n)),
        W.swap(a, v, n), W.refl(Nat.add(a, Nat.add(v, n))))
    case +h <> +t 1n++j:
      +next = U32.inc(s)
      +a = cost(s, h)
      +old = cost(offset(j, next), W.cell(t, j))
      +v = cost(offset(j, next), c)
      +after = travel(W.set(t, j, c), next)
      %W.swap(a, old, after) : W.Le(_, Nat.add(v, Nat.add(a, travel(t, next))))
      %W.swap(a, v, travel(t, next)) : W.Le(Nat.add(a, Nat.add(old, after)), _)
      W.plus_le(a, Nat.add(old, after), Nat.add(v, travel(t, next)), write(t, next, j, c))

def inserted(+b: C.Board, +s: U32, +i: Nat, +c: C.Cell) ->
    W.Le(travel(W.set(b, i, c), s), Nat.add(cost(offset(i, s), c), travel(b, s))):
  +after = travel(W.set(b, i, c), s)
  +old = cost(offset(i, s), W.cell(b, i))
  W.trans(after, Nat.add(old, after), Nat.add(cost(offset(i, s), c), travel(b, s)), W.allowance(old, after), write(b, s, i, c))

# These finite checks certify the indices actually enumerated by legal_moves.
# Check the four distance inequalities once per rank, then show that the
# enumerated squares have the expected index and a rank in this range.
def nearer(+r: U32, +n: U32) -> Bool:
  +next = U32.add(r, n)
  Nat.is_lt(distance(True{}, next), distance(True{}, r)) && Nat.is_lt(distance(False{}, r), distance(False{}, next))

def closer(s: U32, n: U32) -> Bool: nearer(C.rank(s), n)

def forward_rank(+u: Unit, +r: U32) -> Bool: nearer(r, 1) && nearer(r, 2)

def coordinate(+s: U32) -> Bool:
  U32.is_eq(offset(U32.to_nat(s), 0), s) && U32.is_lt(Fast.rank(s), 8)

def bounds(+s: U32, yes: {coordinate(s) == True{} : Bool}) -> {closer(s, 1) && closer(s, 2) == True{} : Bool}:
  range = Equal.trans(Bool,U32.is_lt(C.rank(s),8),U32.is_lt(Fast.rank(s),8),True{},
    Equal.cong(U32,Bool,x => U32.is_lt(x,8),C.rank(s),Fast.rank(s),Fast.exact(s)),
    K.and_right(U32.is_eq(offset(U32.to_nat(s), 0), s), U32.is_lt(Fast.rank(s), 8), yes))
  Range.at(~Unit, ~forward_rank, 8n, Unit{}, C.rank(s), {==}, range, {==})

def squares(n: Nat) -> Bool:
  match n:
    case 0n: True{}
    case 1n++i: coordinate(U32.from_nat(i)) && squares(i)

def all_squares() -> {squares(64n) == True{} : Bool}:
  {==}

def located(+s: U32, ok: {coordinate(s) == True{} : Bool}) -> {offset(U32.to_nat(s), 0) == s : U32}:
  +a = offset(U32.to_nat(s), 0)
  Move.eq_u32(a, s, K.and_left(U32.is_eq(a, s), U32.is_lt(Fast.rank(s), 8), ok))

def less(+a: Nat, +b: Nat, yes: {Nat.is_lt(a, b) == True{} : Bool}) -> W.Le(1n+a, b):
  match a b:
    case 0n 0n: Move.absurd_bool(yes)
    case 0n 1n+_: Unit{}
    case 1n+k 0n: Move.absurd_bool(yes)
    case 1n++k 1n++m: less(k, m, yes)

def or_elim(-A: Type, +x: Bool, +y: Bool, yes: {x || y == True{} : Bool},
            left: {x == True{} : Bool} -> A, right: {y == True{} : Bool} -> A) -> A:
  match x:
    case True{}: left({==})
    case False{}: right(yes)

def advance_white(+x: Bool, +y: Bool, yes: {(x && True{}) || (y && False{}) == True{} : Bool}) -> {x == True{} : Bool}:
  match x:
    case True{}: {==}
    case False{}: Equal.trans(Bool, False{}, y && False{}, True{}, Equal.sym(Bool, y && False{}, False{}, Move.and_false(y)), yes)

def advance_black(+x: Bool, +y: Bool, yes: {(x && False{}) || (y && True{}) == True{} : Bool}) -> {y == True{} : Bool}:
  match y:
    case True{}: {==}
    case False{}:
      %Move.and_false(x) : {_ || False{} == True{} : Bool}
      yes

def advances(+w: Bool, +a: U32, +b: U32, +n: U32, near_a: {closer(a, n) == True{} : Bool}, near_b: {closer(b, n) == True{} : Bool},
             yes: {C.advance(w, a, b, n) == True{} : Bool}) -> W.Le(1n+distance(w, C.rank(b)), distance(w, C.rank(a))):
  match w:
    case True{}:
      +r = C.rank(a)
      +next = U32.add(r, n)
      eq = Move.eq_u32(next, C.rank(b), advance_white(U32.is_eq(next, C.rank(b)), U32.is_eq(U32.add(C.rank(b), n), r), yes))
      %eq : W.Le(1n+distance(True{}, _), distance(True{}, r))
      less(distance(True{}, next), distance(True{}, r), K.and_left(Nat.is_lt(distance(True{}, next), distance(True{}, r)), Nat.is_lt(distance(False{}, r), distance(False{}, next)), near_a))
    case False{}:
      +r = C.rank(b)
      +next = U32.add(r, n)
      eq = Move.eq_u32(next, C.rank(a), advance_black(U32.is_eq(U32.add(C.rank(a), n), r), U32.is_eq(next, C.rank(a)), yes))
      %eq : W.Le(1n+distance(False{}, r), distance(False{}, _))
      less(distance(False{}, r), distance(False{}, next), K.and_right(Nat.is_lt(distance(True{}, next), distance(True{}, r)), Nat.is_lt(distance(False{}, r), distance(False{}, next)), near_b))

def forward(-A: Type, +start: Bool, +one: Bool, +home: Bool, +two: Bool, +clear: Bool, +diagonal: Bool, +capture: Bool,
            yes: {(start && (one || (home && two && clear))) || ((diagonal && one) && capture) == True{} : Bool},
            walk: {one == True{} : Bool} -> A, jump: {two == True{} : Bool} -> A) -> A:
  match one two:
    case True{} _: walk({==})
    case False{} True{}: jump({==})
    case False{} False{}:
      or_elim(A, start && (False{} || (home && False{} && clear)), (diagonal && False{}) && capture, yes,
        straight => jump(K.and_right(home, False{}, K.and_left(home && False{}, clear, K.and_right(start, home && False{} && clear, straight)))),
        takes => walk(K.and_right(diagonal, False{}, K.and_left(diagonal && False{}, capture, takes))))

def pawn_step(+board: C.Board, +w: Bool, +ep: U32, +a: U32, +b: U32, src: {coordinate(a) == True{} : Bool}, dst: {coordinate(b) == True{} : Bool},
             yes: {C.pawn_step(board, w, ep, a, b) == True{} : Bool}) -> W.Le(1n+distance(w, C.rank(b)), distance(w, C.rank(a))):
  +aa = bounds(a, src)
  +bb = bounds(b, dst)
  +straight = U32.is_eq(C.file(a), C.file(b))
  +empty = C.vacant(C.at(board, b))
  +takes = Bool.not(empty) || (U32.is_eq(b, ep) && U32.is_eq(C.rank(a), C.choose(w, 4, 3)) && C.owns(~C.is_pawn, Bool.not(w), C.at(board, C.beside(a, b))))
  forward(W.Le(1n+distance(w, C.rank(b)), distance(w, C.rank(a))), straight && empty, C.advance(w, a, b, 1),
    U32.is_eq(C.rank(a), C.choose(w, 1, 6)), C.advance(w, a, b, 2), C.clear(board, 0, a, b), U32.is_eq(C.delta(C.file(a), C.file(b)), 1), takes, yes,
    step => advances(w, a, b, 1, K.and_left(closer(a, 1), closer(a, 2), aa), K.and_left(closer(b, 1), closer(b, 2), bb), step),
    jump => advances(w, a, b, 2, K.and_right(closer(a, 1), closer(a, 2), aa), K.and_right(closer(b, 1), closer(b, 2), bb), jump))
