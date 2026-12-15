import Base
import ./four_man_index.bend as I

# Address bits are turn, then six bits per mobile man. Use one 64-bit
# origin mask per field instead of a heap node per predecessor. The
# location function maps a move address to the appropriate scratch slot.
# Only the king of the moving side and its own officers can be
# predecessors. A pawn plane has at most one mobile non-king piece.
type Fields is Data:
  Kings{}
  First{}
  Second{}
  Both{}

def stride(fields: Fields) -> Nat:
  match fields:
    case Kings{}: 1n
    case Both{}: 3n
    case _: 2n

type Work is Type:
  Work{fields: Fields, masks: Array<U32>, extra: Array<List<&2, U32>>, state: Array<U32>, wave: List<&2, U32>}

def allocate(+fields: Fields, +bits: Nat) -> Work:
  Work{fields, Array.new(U32, Nat.add(stride(fields), bits), 0), Array.new(List<&2, U32>, bits, []), Array.new(U32, bits, 0), []}

def start(bits: Nat) -> Work: allocate(First{}, bits)

def direct(+k: U32) -> U32: k

# On boards with one mobile officer, graph traversal varies its square
# fastest. Keep all 64 such positions together and leave flags above
# the three square fields untouched.
def grouped(+k: U32) -> U32:
  +flags = U32.and(k, U32.not(524287))
  U32.or(flags, U32.or(U32.shln(U32.and(k, 8191), 6n), I.square(k, 13n)))

# Pawn planes also use the turn as their high bit. The six officer
# bits stay together at the bottom for consecutive reads.
def plane(+k: U32) -> U32:
  U32.or(U32.shln(U32.and(k, 1), 18n), U32.or(U32.shln(U32.and(k, 8190), 5n), I.square(k, 13n)))

def offset(field: U32) -> Nat: U32.to_nat((1 + 6 * field : U32))

def replace(+k: U32, +shift: Nat, s: U32) -> U32:
  U32.or(U32.and(k, U32.not(U32.shln(63, shift))), U32.shln(s, shift))

def order(+k: U32, need: Bool) -> U32:
  match need:
    case False{}: k
    case True{}: replace(replace(k, 13n, I.square(k, 19n)), 19n, I.square(k, 13n))

def canonical(+k: U32, sorted: Bool) -> U32:
  order(k, sorted && U32.is_lt(I.square(k, 19n), I.square(k, 13n)))

def back(+child: U32, field: U32, from: U32, sorted: Bool) -> U32:
  canonical(replace(U32.xor(child, 1), offset(field), from), sorted)

# For an ordinary quiet move, all reverse moves of one man fit in 64 bits.
# Castling and changes of rights go through the sparse list.
type Link is Data:
  Origin{field: U32, square: U32}
  Exceptional{}

def crossing(a: Bool, b: Bool, x: U32, y: U32) -> Link:
  match a b:
    case True{} _: Origin{3, x}
    case False{} True{}: Origin{2, y}
    case False{} False{}: Exceptional{}

def reordered(+p: U32, +q: U32, sorted: Bool) -> Link:
  match sorted:
    case False{}: Exceptional{}
    case True{}:
      +x = I.square(p, 13n)
      +y = I.square(p, 19n)
      crossing(U32.is_eq(back(q, 3, x, True{}), p), U32.is_eq(back(q, 2, y, True{}), p), x, y)

def field_of(d: U32) -> U32:
  +bit = U32.from_nat(U32.ctz(d))
  U32.div(U32.sub(bit, 1), 6)

def regular(ok: Bool, +p: U32, q: U32, sorted: Bool, +field: U32) -> Link:
  match ok:
    case True{}: Origin{field, I.square(p, offset(field))}
    case False{}: reordered(p, q, sorted)

def direction(+p: U32, +q: U32, sorted: Bool, +diff: U32) -> Link:
  +field = field_of(diff)
  mask = U32.shln(63, offset(field))
  regular(U32.is_lt(field, 4) && U32.is_eq(U32.and(diff, U32.not(mask)), 0), p, q, sorted, field)

def append_parent(+i: U32, k: U32, read: Array<List<&2, U32>> & List<&2, U32>) -> Array<List<&2, U32>>:
  (a, xs) = read
  Array.set(List<&2, U32>, a, i, k <> xs)

# Two distinct moves can reach the same representative. Preserve their
# multiplicity so both count toward a forced loss.
def duplicate(on: Bool, +index: U32, parent: U32, e: Array<List<&2, U32>>) -> Array<List<&2, U32>>:
  match on:
    case False{}: e
    case True{}: append_parent(index, parent, Array.swap(List<&2, U32>, e, index, []))

# An ordinary king origin occupies the first mask. Check the actual
# field, since transforming to a symmetric placement can also move
# other men. All exceptions still carry the original parent key.
def king(same: Bool, s: U32) -> Link:
  match same:
    case True{}: Origin{0, s}
    case False{}: Exceptional{}

def channel(kind: Link, fields: Fields, parent: U32) -> Link:
  match kind fields:
    case Exceptional{} _: Exceptional{}
    case Origin{2, s} First{}: Origin{1, s}
    case Origin{2, s} Both{}: Origin{1, s}
    case Origin{2, _} _: Exceptional{}
    case Origin{3, s} Second{}: Origin{1, s}
    case Origin{3, s} Both{}: Origin{2, s}
    case Origin{3, _} _: Exceptional{}
    case Origin{f, s} _:
      king(U32.is_eq(f, U32.and(U32.xor(parent, 1), 1)), s)

def marked(fields: Fields, i: U32, +bit: U32, index: U32, parent: U32, e: Array<List<&2, U32>>, a: Array<U32>, q: List<&2, U32>, read: Array<U32> & U32) -> Work:
  (m, +old) = read
  Work{fields, Array.set(U32, m, i, U32.or(old, bit)), duplicate(U32.is_ne(U32.and(old, bit), 0), index, parent, e), a, q}

def record(kind: Link, +parent: U32, +index: U32, +fields: Fields, m: Array<U32>, e: Array<List<&2, U32>>, a: Array<U32>, q: List<&2, U32>) -> Work:
  match kind:
    case Origin{field, +s}:
      +i = U32.or(U32.shln(index, stride(fields)), U32.or(U32.shl(field), U32.shrn(s, 5n)))
      marked(fields, i, U32.shln(1, U32.to_nat(U32.and(s, 31))), index, parent, e, a, q, m[i])
    case Exceptional{}:
      Work{fields, m, append_parent(index, parent, Array.swap(List<&2, U32>, e, index, [])), a, q}

def put_link(kind: Link, +parent: U32, index: U32, w: Work) -> Work:
  Work{+fields, m, e, a, q} = w
  record(channel(kind, fields, parent), parent, index, fields, m, e, a, q)

def link(~location: @+k:U32 -> U32, +p: U32, +q: U32, w: Work) -> Work:
  put_link(direction(p, q, False{}, U32.xor(p, U32.xor(q, 1))), p, location(q), w)

# A losing child proves a win for each predecessor. A predecessor loses
# when its last child wins. Propagating one distance at a time makes
# the first winning move the shortest one.
# Only one field is live at a time. The upper half counts replies
# still open. The lower half holds a settled distance (2*d+1 for wins,
# 2*d+2 for losses) or zero for a draw after the queue empties.
def code(state: U32) -> U32: U32.and(state, 65535)

# Queue entries use one spare bit above the (at most 29-bit) move key
# to record which side of the recurrence to propagate. The next wave
# can then process a child without fetching its label again.
def queued(k: U32, value: U32) -> U32: U32.or(k, U32.shln(value, 31n))

def label(~location: @+k:U32 -> U32, +k: U32, +value: U32, w: Work) -> Work:
  match w:
    case Work{fields, m, e, a, q}: Work{fields, m, e, Array.set(U32, a, location(k), value), queued(k, value) <> q}

def seed(~location: @+k:U32 -> U32, +k: U32, +n: U32, w: Work) -> Work:
  match n:
    case 0: label(~location, k, 2, w)
    case _:
      Work{fields, m, e, a, q} = w
      Work{fields, m, e, Array.set(U32, a, location(k), U32.shln(n, 16n)), q}

def visit(pending: Bool, final: Bool, k: U32, +next: U32, i: U32, old: U32, w: Work) -> Work:
  match pending final w:
    case False{} _ _: w
    case True{} True{} Work{fields, m, e, a, q}: Work{fields, m, e, Array.set(U32, a, i, next), queued(k, next) <> q}
    case True{} False{} Work{fields, m, e, a, q}: Work{fields, m, e, Array.set(U32, a, i, U32.sub(old, 65536)), q}

def discover(fields: Fields, k: U32, next: U32, lost: Bool, i: U32, m: Array<U32>, e: Array<List<&2, U32>>, q: List<&2, U32>, read: Array<U32> & U32) -> Work:
  (a, +old) = read
  visit(U32.is_ge(old, 65536), lost || U32.is_eq(old, 65536), k, next, i, old, Work{fields, m, e, a, q})

def parent(~location: @+k:U32 -> U32, +k: U32, next: U32, lost: Bool, w: Work) -> Work:
  match w:
    case Work{fields, m, e, a, q}:
      +i = location(k)
      discover(fields, k, next, lost, i, m, e, q, Array.get(U32, a, i))

def list_parents(~location: @+k:U32 -> U32, xs: List<&2, U32>, +next: U32, +lost: Bool, w: Work) -> Work:
  match xs:
    case Nil{}: w
    case k <> rest: list_parents(~location, rest, next, lost, parent(~location, k, next, lost, w))

def bits(~location: @+k:U32 -> U32, fuel: Nat, mask: U32, +field: U32, +base: U32, +child: U32, +sort: Bool, +next: U32, +lost: Bool, w: Work) -> Work:
  match fuel mask:
    case 0n _: w
    case _ 0: w
    case 1n+n +m:
      from = U32.add(base, U32.from_nat(U32.ctz(m)))
      bits(~location, n, U32.and(m, U32.sub(m, 1)), field, base, child, sort, next, lost, parent(~location, back(child, field, from, sort), next, lost, w))

def word(~location: @+k:U32 -> U32, base: U32, k: U32, man: U32, sort: Bool, next: U32, lost: Bool,
         fields: Fields, e: Array<List<&2, U32>>, a: Array<U32>, q: List<&2, U32>, read: Array<U32> & U32) -> Work:
  (m, mask) = read
  bits(~location, 32n, mask, man, base, k, sort, next, lost, Work{fields, m, e, a, q})

def half(~location: @+k:U32 -> U32, i: U32, base: U32, k: U32, man: U32, sort: Bool, next: U32, lost: Bool, w: Work) -> Work:
  Work{fields, m, e, a, q} = w
  word(~location, base, k, man, sort, next, lost, fields, e, a, q, m[i])

def field(~location: @+k:U32 -> U32, +i: U32, +k: U32, +man: U32, +sort: Bool, +next: U32, +lost: Bool, w: Work) -> Work:
  left = half(~location, i, 0, k, man, sort, next, lost, w)
  half(~location, U32.inc(i), 32, k, man, sort, next, lost, left)

def officers(~location: @+k:U32 -> U32, fields: Fields, +i: U32, +k: U32, +sort: Bool, +next: U32, +lost: Bool, w: Work) -> Work:
  match fields:
    case Kings{}: w
    case First{}: field(~location, U32.add(i, 2), k, 2, False{}, next, lost, w)
    case Second{}: field(~location, U32.add(i, 2), k, 3, False{}, next, lost, w)
    case Both{}:
      left = field(~location, U32.add(i, 2), k, 2, sort, next, lost, w)
      field(~location, U32.add(i, 4), k, 3, sort, next, lost, left)

def specials(~location: @+k:U32 -> U32, next: U32, lost: Bool, fields: Fields, m: Array<U32>, a: Array<U32>, q: List<&2, U32>, read: Array<List<&2, U32>> & List<&2, U32>) -> Work:
  (e, xs) = read
  list_parents(~location, xs, next, lost, Work{fields, m, e, a, q})

def expand(~location: @+k:U32 -> U32, +i: U32, +k: U32, +won: U32, sort: Bool, +lost: Bool, w: Work) -> Work:
  Work{+fields, m, e, a, q} = w
  +next = Bool.pick(U32, lost, won, U32.inc(won))
  +base = U32.shln(i, stride(fields))
  extended = specials(~location, next, lost, fields, m, a, q, Array.swap(List<&2, U32>, e, i, []))
  kings = field(~location, base, k, U32.and(k, 1), False{}, next, lost, extended)
  officers(~location, fields, base, k, sort, next, lost, kings)

def wave(~location: @+k:U32 -> U32, xs: List<&2, U32>, +won: U32, +sort: Bool, w: Work) -> Work:
  match xs:
    case Nil{}: w
    case +entry <> rest:
      +k = U32.and(entry, 2147483647)
      lost = U32.is_lt(entry, 2147483648)
      wave(~location, rest, won, sort, expand(~location, location(k), k, won, sort, lost, w))

def solve(~location: @+k:U32 -> U32, fuel: Nat, +won: U32, +sort: Bool, w: Work) -> Array<U32>:
  match fuel w:
    case 0n Work{_, _, _, a, _}: a
    case 1n+_ Work{_, _, _, a, Nil{}}: a
    case 1n+n Work{fields, m, e, a, k <> rest}:
      solve(~location, n, U32.add(won, 2), sort, wave(~location, k <> rest, won, sort, Work{fields, m, e, a, []}))

# Every quiet edge changes the side to move. Keep a separate reverse
# index and distance array for each side. Each worker owns its writes
# and needs only the other worker's list of newly settled children.
# The turn is the high address bit. Indexing the half-sized arrays
# discards it, and joining their results restores it.
def exchange(~location: @+k:U32 -> U32, fuel: Nat, +won: U32, +sort: Bool, black: Work, white: Work) -> Array<U32>:
  match fuel black white:
    case 0n Work{_, _, _, a, _} Work{_, _, _, b, _}: ANode{a, b}
    case 1n+_ Work{_, _, _, a, Nil{}} Work{_, _, _, b, Nil{}}: ANode{a, b}
    case 1n+n Work{fields, m, e, a, x} Work{other, h, f, b, y}:
      l r = wave(~location, y, won, sort, Work{fields, m, e, a, []}) wave(~location, x, won, sort, Work{other, h, f, b, []})
      exchange(~location, n, U32.add(won, 2), sort, l, r)

def paired(~location: @+k:U32 -> U32, fuel: Nat, sort: Bool, work: Work & Work) -> Array<U32>:
  (l, r) = work
  exchange(~location, fuel, 3, sort, l, r)
