import Base

# Geometry for proposing clock profiles. A mask contains a bit per square.
# K, N, B, R, Q, white pawn, black pawn and empty use tags 0 through 7.
type Mask is Data:
  Mask{low: U32, high: U32}

def blank() -> Mask: Mask{0, 0}

def choose(on: Bool, a: U32, b: U32) -> U32:
  match on:
    case True{}: a
    case False{}: b

def select(on: Bool, a: Mask, b: Mask) -> Mask:
  match on:
    case True{}: a
    case False{}: b

def bit(s: U32) -> U32: U32.shln(1, U32.to_nat(s))

def square(+s: U32) -> Mask: Mask{bit(s), bit(U32.xor(s, 32))}

def joined(a: Mask, b: Mask) -> Mask:
  Mask{x, y} = a
  Mask{u, v} = b
  Mask{U32.or(x, u), U32.or(y, v)}

def overlap(a: Mask, b: Mask) -> Mask:
  Mask{x, y} = a
  Mask{u, v} = b
  Mask{U32.and(x, u), U32.and(y, v)}

def remove(a: Mask, b: Mask) -> Mask:
  Mask{x, y} = a
  Mask{u, v} = b
  Mask{U32.and(x, U32.not(u)), U32.and(y, U32.not(v))}

def count(a: Mask) -> U32:
  Mask{x, y} = a
  U32.from_nat(Nat.add(U32.popcount(x), U32.popcount(y)))

def contains(a: Mask, +s: U32) -> Bool:
  Mask{x, y} = a
  U32.is_ne(U32.and(choose(U32.is_lt(s, 32), x, y), bit(U32.and(s, 31))), 0)

def file(x: U32) -> U32: U32.and(x, 7)
def rank(x: U32) -> U32: U32.shrn(x, 3n)
def delta(+a: U32, +b: U32) -> U32: U32.sub(U32.max(a, b), U32.min(a, b))

def far(+s: U32, +t: U32) -> Bool:
  U32.is_gt(U32.max(delta(file(s), file(t)), delta(rank(s), rank(t))), 1)

def show_move(on: Bool, +v: Mask, s: U32) -> Mask:
  match on:
    case True{}: joined(v, square(s))
    case False{}: v

def targets(n: Nat, +kind: U32, +a: U32, acc: Mask) -> Mask:
  match n:
    case 0n: acc
    case 1n++j:
      +b = U32.from_nat(j)
      +f = delta(file(a), file(b))
      +r = delta(rank(a), rank(b))
      +diag = U32.is_eq(f, r)
      +orth = U32.is_zero(U32.mul(f, r))
      +step = U32.is_eq(f, 1) && U32.is_eq(r, 1)
      +on = (U32.is_eq(kind, 0) && U32.is_eq(U32.max(f, r), 1)) ||
            (U32.is_eq(kind, 1) && U32.is_eq(U32.mul(f, r), 2)) ||
            (U32.is_eq(kind, 2) && diag) ||
            (U32.is_eq(kind, 3) && orth) ||
            (U32.is_eq(kind, 4) && (diag || orth)) ||
            (U32.is_eq(kind, 5) && step && U32.is_lt(a, b)) ||
            (U32.is_eq(kind, 6) && step && U32.is_gt(a, b))
      targets(j, kind, a, show_move(on && U32.is_ne(a, b), acc, b))

def line(n: Nat, +a: U32, +step: U32, +len: U32, acc: Mask) -> Mask:
  match n:
    case 0n: acc
    case 1n+j:
      +b = U32.add(a, step)
      +on = U32.is_ne(len, 0) && U32.is_lt(b, 64) && Bool.not(far(a, b))
      line(j, b, step, choose(on, U32.sub(len, 1), 0), show_move(on, acc, b))

def sign(+s: U32, +t: U32) -> U32:
  choose(U32.is_lt(s, t), 1, choose(U32.is_eq(s, t), 0, 4294967295))

def put(a: Array<U32>, +i: U32, m: Mask) -> Array<U32>:
  Mask{x, y} = m
  a[i] <- x
  a[U32.inc(i)] <- y
  a

def ray(on: Bool, +s: U32, +t: U32, +len: U32, +i: U32, a: Array<U32>) -> Array<U32>:
  match on:
    case False{}: a
    case True{}:
      +d = U32.add(sign(file(s), file(t)), U32.shln(sign(rank(s), rank(t)), 3n))
      b = put(a, i, line(7n, t, d, 7, blank()))
      put(b, U32.add(8192, i), line(7n, s, d, U32.sub(len, 1), blank()))

def expand(n: Nat, a: Array<U32>) -> Array<U32>:
  match n:
    case 0n: a
    case 1n++j:
      +k = U32.from_nat(j)
      +s = U32.shrn(k, 6n)
      +t = U32.and(k, 63)
      +f = delta(file(s), file(t))
      +r = delta(rank(s), rank(t))
      +on = U32.is_ne(s, t) && (U32.is_eq(f, r) || U32.is_zero(U32.mul(f, r)))
      expand(j, ray(on, s, t, U32.max(f, r), U32.shl(k), a))

def load(n: Nat, a: Array<U32>) -> Array<U32>:
  match n:
    case 0n: a
    case 1n++j:
      +k = U32.from_nat(j)
      t = targets(64n, U32.shrn(k, 6n), U32.and(k, 63), blank())
      load(j, put(a, U32.add(16384, U32.shl(k)), t))

def geometry() -> Array<U32>: expand(4096n, load(512n, Array.new(U32, 15n, 0)))

def high(x: U32, v: Array<U32> & U32) -> Array<U32> & Mask:
  (a, y) = v
  (a, Mask{x, y})

def low(i: U32, v: Array<U32> & U32) -> Array<U32> & Mask:
  (a, x) = v
  high(x, a[U32.inc(i)])

def fetch(a: Array<U32>, +i: U32) -> Array<U32> & Mask:
  low(i, a[i])

def cut(m: Mask, read: Array<U32> & Mask) -> Array<U32> & Mask:
  (b, tail) = read
  (b, remove(m, tail))

def restrict(m: Mask, read: Array<U32> & Mask) -> Array<U32> & Mask:
  (b, path) = read
  (b, overlap(m, path))

def key(s: U32, t: U32) -> U32: U32.or(U32.shln(s, 7n), U32.shl(t))

def attacks(a: Array<U32>, kind: U32, s: U32) -> Array<U32> & Mask:
  fetch(a, U32.add(16384, key(kind, U32.and(s, 63))))

def slider(+kind: U32) -> Bool: U32.is_ge(kind, 2) && U32.is_le(kind, 4)
def officer(+kind: U32) -> Bool: U32.is_ge(kind, 1) && U32.is_le(kind, 4)

def trim(active: Bool, a: Array<U32>, m: Mask, s: U32, t: U32) -> Array<U32> & Mask:
  match active:
    case False{}: (a, m)
    case True{}: cut(m, fetch(a, key(s, t)))

def pin(active: Bool, a: Array<U32>, m: Mask, s: U32, t: U32) -> Array<U32> & Mask:
  match active:
    case False{}: (a, m)
    case True{}: restrict(m, fetch(a, U32.add(8192, key(s, t))))
