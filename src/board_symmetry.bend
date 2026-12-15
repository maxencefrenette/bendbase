import Base
import ../laws/move_rules.bend as C
import ./board_attacks.bend as D
import ./square_range.bend as R
import ./king_safety.bend as K
import ./kvk_move.bend as M

# Flip files, ranks, then optionally transpose. A certificate for these
# eight maps checks the actual chess predicates on their finite domains.
# It is independent of the position, material and search depth.
def bit(code: U32, mask: U32) -> Bool: U32.is_ne(U32.and(code, mask), 0)

def square(+f: U32, s: U32) -> U32:
  mask = U32.or(C.choose(bit(f, 1), 7, 0), C.choose(bit(f, 2), 56, 0))
  +v = U32.xor(s, mask)
  C.choose(bit(f, 4), U32.or(U32.shln(C.file(v), 3n), C.rank(v)), v)

def inverse(+f: U32) -> U32:
  C.choose(bit(f, 4), U32.or(4, U32.or(U32.shl(U32.and(f, 1)), U32.shr(U32.and(f, 2)))), f)

def same(x: Bool, y: Bool) -> Bool: Bool.not(Bool.xor(x, y))

def agree(+x: Bool, +y: Bool, ok: {same(x, y) == True{} : Bool}) -> {x == y : Bool}:
  match x y:
    case True{} True{}: {==}
    case True{} False{}: Equal.sym(Bool, False{}, True{}, ok)
    case False{} True{}: ok
    case False{} False{}: {==}

def king(+a: U32, +b: U32) -> Bool: C.attacks_from([], True{}, C.King{}, a, b)
def knight(+a: U32, +b: U32) -> Bool: C.attacks_from([], True{}, C.Knight{}, a, b)

type Line is Data:
  Line{f: U32, a: U32, b: U32}

def between(+l: Line, +s: U32) -> Bool:
  match l:
    case Line{+f, +a, +b}: same(C.between(a, b, s), C.between(square(f, a), square(f, b), square(f, s)))

type Origin is Data:
  Origin{n: Nat, f: U32, a: U32}

def leaps(+a: U32, +b: U32, +x: U32, +y: U32) -> Bool:
  same(king(a, b), king(x, y)) && same(knight(a, b), knight(x, y))

def rays(+a: U32, +b: U32, +x: U32, +y: U32) -> Bool:
  same(D.straight(a, b), D.straight(x, y)) && (same(D.diagonal(a, b), D.diagonal(x, y)) && same(D.queen_line(a, b), D.queen_line(x, y)))

def same_index(a: U32, b: U32) -> Bool: Nat.is_eq(U32.to_nat(a), U32.to_nat(b))

def pattern(+a: U32, +b: U32, +x: U32, +y: U32) -> Bool:
  leaps(a, b, x, y) && rays(a, b, x, y)

def squares(+a: U32, +b: U32, +x: U32, +y: U32) -> Bool:
  same(same_index(a, b), same_index(x, y)) && same(U32.is_eq(a, b), U32.is_eq(x, y))

def shape(+f: U32, +a: U32, +b: U32) -> Bool:
  +x = square(f, a)
  +y = square(f, b)
  squares(a, b, x, y) && pattern(a, b, x, y)

# Pawn directions allow only file and rank reflections. Reflecting ranks
# also exchanges the two colors. The number 64 denotes no en-passant target.
def compatible(+f: U32, r: Bool) -> Bool:
  U32.is_lt(f, 4) && same(bit(f, 2), r)

def ep(f: U32, +e: U32) -> U32:
  C.choose(U32.is_lt(e, 64), square(f, e), 64)

def straight(a: U32, b: U32) -> Bool: U32.is_eq(C.file(a), C.file(b))
def pawn(w: Bool, a: U32, b: U32) -> Bool: C.attacks_from([], w, C.Pawn{}, a, b)
def start(w: Bool, a: U32) -> Bool: U32.is_eq(C.rank(a), C.choose(w, 1, 6))
def last(w: Bool, b: U32) -> Bool: U32.is_eq(C.rank(b), C.choose(w, 7, 0))
def fifth(w: Bool, a: U32) -> Bool: U32.is_eq(C.rank(a), C.choose(w, 4, 3))

def skipped(w: Bool, +a: U32, +b: U32) -> U32:
  C.choose(C.advance(w, a, b, 2), U32.div(U32.add(a, b), 2), 64)

def columns(+f: U32, +a: U32, +b: U32, +x: U32, +y: U32) -> Bool:
  same(straight(a, b), straight(x, y)) && (U32.is_lt(C.beside(a, b), 64) && U32.is_eq(square(f, C.beside(a, b)), C.beside(x, y)))

def ranks(+w: Bool, +a: U32, b: U32, +v: Bool, +x: U32, y: U32) -> Bool:
  same(start(w, a), start(v, x)) && (same(last(w, b), last(v, y)) && same(fifth(w, a), fifth(v, x)))

def advances(+w: Bool, +a: U32, +b: U32, +v: Bool, +x: U32, +y: U32) -> Bool:
  same(C.advance(w, a, b, 1), C.advance(v, x, y, 1)) && same(C.advance(w, a, b, 2), C.advance(v, x, y, 2))

def targets(+f: U32, +w: Bool, +a: U32, +b: U32, v: Bool, x: U32, y: U32) -> Bool:
  Bool.not(straight(a, b) || pawn(w, a, b)) || U32.is_eq(ep(f, skipped(w, a, b)), skipped(v, x, y))

def pawn_rules(+f: U32, +r: Bool, +w: Bool, +a: U32, +b: U32) -> Bool:
  +x = square(f, a)
  +y = square(f, b)
  +v = Bool.xor(r, w)
  (same(pawn(w, a, b), pawn(v, x, y)) && columns(f, a, b, x, y)) &&
    ((ranks(w, a, b, v, x, y) && advances(w, a, b, v, x, y)) && targets(f, w, a, b, v, x, y))

def direction(+f: U32, +r: Bool, +a: U32, +b: U32) -> Bool:
  Bool.not(compatible(f, r)) || (pawn_rules(f, r, False{}, a, b) && pawn_rules(f, r, True{}, a, b))

def tested(+f: U32, +a: U32, +b: U32) -> Bool:
  shape(f, a, b) && (direction(f, False{}, a, b) && direction(f, True{}, a, b))

def target(+o: Origin, +b: U32) -> Bool:
  match o:
    case Origin{n, +f, +a}: tested(f, a, b) && R.every(~Line, ~between, n, Line{f, a, b})

type Maps is Data:
  Maps{n: Nat, forward: U32, backward: U32}

def round_trip(+f: U32, g: U32, +a: U32) -> Bool:
  +x = square(f, a)
  U32.is_lt(x, 64) && U32.is_eq(square(g, x), a)

def source(+m: Maps, +a: U32) -> Bool:
  match m:
    case Maps{+n, +f, g}: round_trip(f, g, a) && R.every(~Origin, ~target, n, Origin{n, f, a})

def valid(+n: Nat, f: U32, g: U32) -> Bool: R.every(~Maps, ~source, n, Maps{n, f, g})

def pair(+n: Nat, +f: U32) -> Bool:
  +g = inverse(f)
  valid(n, f, g) && valid(n, g, f)

def checked(+n: Nat) -> Bool: R.every(~Nat, ~pair, 8n, n)

def Verified(+n: Nat, +f: U32, +g: U32) -> Data:
  Sigma<&2, &2, {valid(n, f, g) == True{} : Bool}, _ => {valid(n, g, f) == True{} : Bool}>

def Good(+f: U32, +g: U32) -> Data:
  Sigma<&2, &2, Nat, n => Sigma<&2, &2, {n == 64n : Nat}, _ => Verified(n, f, g)>>

def certified(+n: Nat, +eq: {n == 64n : Nat}, +f: U32, small: {U32.is_lt(f, 8) == True{} : Bool}, ok: {checked(n) == True{} : Bool}) ->
    Good(f, inverse(f)):
  +yes = R.at(~Nat, ~pair, 8n, n, f, {==}, small, ok)
  +a = valid(n, f, inverse(f))
  +b = valid(n, inverse(f), f)
  (n, (eq, (K.and_left(a, b, yes), K.and_right(a, b, yes))))

def reversed(+f: U32, +g: U32, ok: Good(f, g)) -> Good(g, f):
  (+n, rest) = ok
  (eq, p) = rest
  (a, b) = p
  (n, (eq, (b, a)))

def mapped(+f: U32, +g: U32, +a: U32, ok: Good(f, g), inside: R.inside(a)) ->
    {round_trip(f, g, a) == True{} : Bool}:
  (+n, rest) = ok
  (+eq, p) = rest
  (forward, _) = p
  K.and_left(round_trip(f, g, a), R.every(~Origin, ~target, n, Origin{n, f, a}),
    R.take(~Maps, ~source, n, Maps{n, f, g}, a, eq, inside, forward))

def inside(+f: U32, +g: U32, +a: U32, ok: Good(f, g), ia: R.inside(a)) -> R.inside(square(f, a)):
  K.and_left(U32.is_lt(square(f, a), 64), U32.is_eq(square(g, square(f, a)), a), mapped(f, g, a, ok, ia))

def back(+f: U32, +g: U32, +a: U32, ok: Good(f, g), ia: R.inside(a)) ->
    {square(g, square(f, a)) == a : U32}:
  +x = square(f, a)
  M.eq_u32(square(g, x), a, K.and_right(U32.is_lt(x, 64), U32.is_eq(square(g, x), a), mapped(f, g, a, ok, ia)))

def edge(+n: Nat, +eq: {n == 64n : Nat}, +f: U32, +g: U32, +a: U32, +b: U32, ok: Verified(n, f, g), ia: R.inside(a), ib: R.inside(b)) ->
    {target(Origin{n, f, a}, b) == True{} : Bool}:
  (forward, _) = ok
  +yes = R.take(~Maps, ~source, n, Maps{n, f, g}, a, eq, ia, forward)
  R.take(~Origin, ~target, n, Origin{n, f, a}, b, eq, ib, K.and_right(round_trip(f, g, a), R.every(~Origin, ~target, n, Origin{n, f, a}), yes))

def middle(+f: U32, +g: U32, +a: U32, +b: U32, +s: U32, ok: Good(f, g), ia: R.inside(a), ib: R.inside(b), on: R.inside(s)) ->
    {C.between(a, b, s) == C.between(square(f, a), square(f, b), square(f, s)) : Bool}:
  (+n, rest) = ok
  (+eq, cert) = rest
  +l = {Line{f, a, b} : Line}
  +all = R.every(~Line, ~between, n, l)
  +yes = K.and_right(tested(f, a, b), all, edge(n, eq, f, g, a, b, cert, ia, ib))
  agree(C.between(a, b, s), C.between(square(f, a), square(f, b), square(f, s)), R.take(~Line, ~between, n, l, s, eq, on, yes))

def tested_ok(+f: U32, +g: U32, +a: U32, +b: U32, ok: Good(f, g), ia: R.inside(a), ib: R.inside(b)) ->
    {tested(f, a, b) == True{} : Bool}:
  (+n, rest) = ok
  (+eq, cert) = rest
  K.and_left(tested(f, a, b), R.every(~Line, ~between, n, Line{f, a, b}), edge(n, eq, f, g, a, b, cert, ia, ib))

def shape_ok(+f: U32, +g: U32, +a: U32, +b: U32, ok: Good(f, g), ia: R.inside(a), ib: R.inside(b)) ->
    {shape(f, a, b) == True{} : Bool}:
  K.and_left(shape(f, a, b), direction(f, False{}, a, b) && direction(f, True{}, a, b), tested_ok(f, g, a, b, ok, ia, ib))

def side(+r: Bool, +f: U32, +a: U32, +b: U32, ok: {direction(f, False{}, a, b) && direction(f, True{}, a, b) == True{} : Bool}) ->
    {direction(f, r, a, b) == True{} : Bool}:
  match r:
    case False{}: K.and_left(direction(f, False{}, a, b), direction(f, True{}, a, b), ok)
    case True{}: K.and_right(direction(f, False{}, a, b), direction(f, True{}, a, b), ok)

def rules(+f: U32, +g: U32, +r: Bool, +w: Bool, +a: U32, +b: U32, ok: Good(f, g), ia: R.inside(a), ib: R.inside(b), yes: {compatible(f, r) == True{} : Bool}) ->
    {pawn_rules(f, r, w, a, b) == True{} : Bool}:
  match w:
    case False{}:
      +left = pawn_rules(f, r, False{}, a, b)
      +right = pawn_rules(f, r, True{}, a, b)
      both = K.and_right(shape(f, a, b), direction(f, False{}, a, b) && direction(f, True{}, a, b), tested_ok(f, g, a, b, ok, ia, ib))
      cert = side(r, f, a, b, both)
      K.and_left(left, right, Equal.trans(Bool, left && right, direction(f, r, a, b), True{},
        Equal.cong(Bool, Bool, q => Bool.not(q) || (left && right), True{}, compatible(f, r), Equal.sym(Bool, compatible(f, r), True{}, yes)), cert))
    case True{}:
      +left = pawn_rules(f, r, False{}, a, b)
      +right = pawn_rules(f, r, True{}, a, b)
      both = K.and_right(shape(f, a, b), direction(f, False{}, a, b) && direction(f, True{}, a, b), tested_ok(f, g, a, b, ok, ia, ib))
      cert = side(r, f, a, b, both)
      K.and_right(left, right, Equal.trans(Bool, left && right, direction(f, r, a, b), True{},
        Equal.cong(Bool, Bool, q => Bool.not(q) || (left && right), True{}, compatible(f, r), Equal.sym(Bool, compatible(f, r), True{}, yes)), cert))

# A predicate and its transform have the same universal quantification.
# In each unequal case the inverse map supplies the missing witness.
def pull(~A: Data, ~p: @+a:A -> @+s:U32 -> Bool,
         +f: U32, +g: U32, +a: A, +b: A, +ok: Good(f, g),
         one: @+s:U32 -> R.inside(s) -> {p(a, s) == p(b, square(f, s)) : Bool},
         +yes: {R.every(~A, ~p, 64n, b) == True{} : Bool}) ->
    {R.every(~A, ~p, 64n, a) == True{} : Bool}:
  R.prove(~A, ~p, 64n, a, {==}, +s => +on =>
    Equal.trans(Bool, p(a, s), p(b, square(f, s)), True{}, one(s, on), R.take(~A, ~p, 64n, b, square(f, s), {==}, inside(f, g, s, ok, on), yes)))

def undo(~A: Data, ~p: @+a:A -> @+s:U32 -> Bool,
         +f: U32, +g: U32, +a: A, +b: A, +ok: Good(f, g),
         one: @+s:U32 -> R.inside(s) -> {p(a, s) == p(b, square(f, s)) : Bool},
         +s: U32, +on: R.inside(s)) ->
    {p(b, s) == p(a, square(g, s)) : Bool}:
  +x = square(g, s)
  +rev = reversed(f, g, ok)
  %back(g, f, s, rev, on) : {p(b, _) == p(a, x) : Bool}
  Equal.sym(Bool, p(a, x), p(b, square(f, x)), one(x, inside(g, f, s, rev, on)))

def cases(~A: Data, ~p: @+a:A -> @+s:U32 -> Bool,
          +f: U32, +g: U32, +a: A, +b: A, +ok: Good(f, g),
          one: @+s:U32 -> R.inside(s) -> {p(a, s) == p(b, square(f, s)) : Bool},
          +l: Bool, +r: Bool, +left: {R.every(~A, ~p, 64n, a) == l : Bool}, +right: {R.every(~A, ~p, 64n, b) == r : Bool}) ->
    {l == r : Bool}:
  match l r:
    case False{} False{}: {==}
    case True{} True{}: {==}
    case False{} True{}:
      +x = R.every(~A, ~p, 64n, a)
      Equal.trans(Bool, False{}, x, True{}, Equal.sym(Bool, x, False{}, left), pull(~A, ~p, f, g, a, b, ok, one, right))
    case True{} False{}:
      +y = R.every(~A, ~p, 64n, b)
      Equal.trans(Bool, True{}, y, False{}, Equal.sym(Bool, y, True{},
        pull(~A, ~p, g, f, b, a, reversed(f, g, ok), +s => on => undo(~A, ~p, f, g, a, b, ok, one, s, on), left)), right)

def permute(~A: Data, ~p: @+a:A -> @+s:U32 -> Bool,
            +f: U32, +g: U32, +a: A, +b: A, +ok: Good(f, g),
            one: @+s:U32 -> R.inside(s) -> {p(a, s) == p(b, square(f, s)) : Bool}) ->
    {R.every(~A, ~p, 64n, a) == R.every(~A, ~p, 64n, b) : Bool}:
  cases(~A, ~p, f, g, a, b, ok, one, R.every(~A, ~p, 64n, a), R.every(~A, ~p, 64n, b), {==}, {==})

def same_square(+f: U32, +g: U32, +a: U32, +b: U32, ok: Good(f, g), ia: R.inside(a), ib: R.inside(b)) ->
    {same_index(a, b) == same_index(square(f, a), square(f, b)) : Bool}:
  +x = square(f, a)
  +y = square(f, b)
  +eq = K.and_left(squares(a, b, x, y), pattern(a, b, x, y), shape_ok(f, g, a, b, ok, ia, ib))
  agree(same_index(a, b), same_index(x, y), K.and_left(same(same_index(a, b), same_index(x, y)), same(U32.is_eq(a, b), U32.is_eq(x, y)), eq))

def equal_square(+f: U32, +g: U32, +a: U32, +b: U32, ok: Good(f, g), ia: R.inside(a), ib: R.inside(b)) ->
    {U32.is_eq(a, b) == U32.is_eq(square(f, a), square(f, b)) : Bool}:
  +x = square(f, a)
  +y = square(f, b)
  +eq = K.and_left(squares(a, b, x, y), pattern(a, b, x, y), shape_ok(f, g, a, b, ok, ia, ib))
  agree(U32.is_eq(a, b), U32.is_eq(x, y), K.and_right(same(same_index(a, b), same_index(x, y)), same(U32.is_eq(a, b), U32.is_eq(x, y)), eq))

def geometry(+f: U32, +g: U32, +a: U32, +b: U32, ok: Good(f, g), ia: R.inside(a), ib: R.inside(b)) ->
    {pattern(a, b, square(f, a), square(f, b)) == True{} : Bool}:
  +x = square(f, a)
  +y = square(f, b)
  K.and_right(squares(a, b, x, y), pattern(a, b, x, y), shape_ok(f, g, a, b, ok, ia, ib))

def range(~A: Data, ~p: @+a:A -> @+s:U32 -> Bool,
          +f: U32, +g: U32, +a: A, +b: A, +ok: Good(f, g), +n: Nat, eq: {n == 64n : Nat},
          one: @+s:U32 -> R.inside(s) -> {p(a, s) == p(b, square(f, s)) : Bool}) ->
    {R.every(~A, ~p, n, a) == R.every(~A, ~p, n, b) : Bool}:
  %Equal.sym(Nat, n, 64n, eq) : {R.every(~A, ~p, _, a) == R.every(~A, ~p, _, b) : Bool}
  permute(~A, ~p, f, g, a, b, ok, one)
