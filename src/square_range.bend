import Base
import ./move_range.bend as R
import ./king_safety.bend as K
import ./kvk_move.bend as M

# Eliminate and introduce a finite universal quantifier. All the geometric
# certificates and the move specification enumerate squares in this order.
def every(~A: Data, ~p: @+a:A -> @+s:U32 -> Bool, n: Nat, +a: A) -> Bool:
  match n:
    case 0n: True{}
    case 1n++j: p(a, U32.from_nat(j)) && every(~A, ~p, j, a)

def holds(+a: Bool, +b: Bool, x: {a == True{} : Bool}, y: {b == True{} : Bool}) -> {a && b == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, x) : {_ && b == True{} : Bool}
  y

def split(+c: Cmp, +d: Cmp, next: {R.adjacent(c, d) == True{} : Bool}, below: {Cmp.is_lt(d) == True{} : Bool}) ->
    Either<&2, &2, {Cmp.is_lt(c) == True{} : Bool}, {Cmp.is_eq(c) == True{} : Bool}>:
  match c d:
    case LT{} _: Inl{{==}}
    case EQ{} _: Inr{{==}}
    case GT{} LT{}: Inl{next}
    case GT{} EQ{}: Inl{below}
    case GT{} GT{}: Inl{below}

def either(-P: Data, -Q: Data, -R: Type, part: Either<&2, &2, P, Q>, l: P -> R, r: Q -> R) -> R:
  match part:
    case Inl{a}: l(a)
    case Inr{b}: r(b)

def at(~A: Data, ~p: @+a:A -> @+s:U32 -> Bool,
       +n: Nat, +a: A, +s: U32, +fits: {R.fits(n) == True{} : Bool}, below: {U32.is_lt(s, U32.from_nat(n)) == True{} : Bool},
       +ok: {every(~A, ~p, n, a) == True{} : Bool}) -> {p(a, s) == True{} : Bool}:
  match n:
    case 0n: Empty.absurd({p(a, s) == True{} : Bool}, M.absurd_bool(Equal.trans(Bool, False{}, U32.is_lt(s, 0), True{}, Equal.sym(Bool, U32.is_lt(s, 0), False{}, R.nonnegative(s)), below)))
    case 1n++j:
      +i = U32.from_nat(j)
      +can = R.can_inc(i)
      +head = p(a, i)
      +tail = every(~A, ~p, j, a)
      part = split(U32.cmp(s, i), U32.cmp(s, U32.inc(i)), R.step(s, i, K.and_left(can, R.fits(j), fits)), below)
      either({U32.is_lt(s, i) == True{} : Bool}, {U32.is_eq(s, i) == True{} : Bool}, {p(a, s) == True{} : Bool}, part,
        less => at(~A, ~p, j, a, s, K.and_right(can, R.fits(j), fits), less, K.and_right(head, tail, ok)),
        eq => Equal.trans(Bool, p(a, s), head, True{}, Equal.cong(U32, Bool, x => p(a, x), s, i, M.eq_u32(s, i, eq)), K.and_left(head, tail, ok)))

def inside(+s: U32) -> Data: {U32.is_lt(s, 64) == True{} : Bool}

def below(+limit: U32, +s: U32) -> Bool: U32.is_lt(s, limit)

def decide(+b: Bool) -> Either<&2, &2, {b == True{} : Bool}, {b == False{} : Bool}>:
  match b:
    case True{}: Inl{{==}}
    case False{}: Inr{{==}}

def step(~A: Data, ~p: @+a:A -> @+s:U32 -> Bool, +j: Nat, +a: A,
         +bounded: inside(U32.from_nat(j)),
         one: @+s:U32 -> inside(s) -> {p(a, s) == True{} : Bool},
         later: (@+s:U32 -> inside(s) -> {p(a, s) == True{} : Bool}) -> {every(~A, ~p, j, a) == True{} : Bool},
         test: Either<&2, &2, {p(a, U32.from_nat(j)) == True{} : Bool}, {p(a, U32.from_nat(j)) == False{} : Bool}>) ->
    {every(~A, ~p, 1n+j, a) == True{} : Bool}:
  match test:
    case Inl{yes}: holds(p(a, U32.from_nat(j)), every(~A, ~p, j, a), yes, later(one))
    case Inr{no}:
      +x = p(a, U32.from_nat(j))
      yes = one(U32.from_nat(j), bounded)
      Empty.absurd({every(~A, ~p, 1n+j, a) == True{} : Bool}, M.absurd_bool(Equal.trans(Bool, False{}, x, True{}, Equal.sym(Bool, x, False{}, no), yes)))

def prove(~A: Data, ~p: @+a:A -> @+s:U32 -> Bool,
          +n: Nat, +a: A, +bounded: {every(~U32, ~below, n, 64) == True{} : Bool},
          one: @+s:U32 -> inside(s) -> {p(a, s) == True{} : Bool}) ->
    {every(~A, ~p, n, a) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n++j:
      +s = U32.from_nat(j)
      +tail = every(~U32, ~below, j, 64)
      step(~A, ~p, j, a, K.and_left(below(64, s), tail, bounded), one,
        f => prove(~A, ~p, j, a, K.and_right(below(64, s), tail, bounded), f), decide(p(a, s)))

def sized(+n: Nat, +s: U32, eq: {n == 64n : Nat}, yes: inside(s)) ->
    {U32.is_lt(s, U32.from_nat(n)) == True{} : Bool}:
  %Equal.sym(Nat, n, 64n, eq) : {U32.is_lt(s, U32.from_nat(_)) == True{} : Bool}
  yes

def bounded(+n: Nat, eq: {n == 64n : Nat}) -> {R.fits(n) == True{} : Bool}:
  %Equal.sym(Nat, n, 64n, eq) : {R.fits(_) == True{} : Bool}
  {==}

def take(~A: Data, ~p: @+a:A -> @+s:U32 -> Bool, +n: Nat, +a: A, +s: U32, +eq: {n == 64n : Nat}, yes: inside(s),
         ok: {every(~A, ~p, n, a) == True{} : Bool}) -> {p(a, s) == True{} : Bool}:
  at(~A, ~p, n, a, s, bounded(n, eq), sized(n, s, eq, yes), ok)
