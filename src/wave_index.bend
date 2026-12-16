import Base
import ./wave_geometry.bend as G

# A row fixes both kings. Its remaining bits are turn, then zero, one
# or two mobile officers. Pawns stay on fixed squares until a zeroing move.
type Layout is Data:
  Layout{first: U32, second: U32, first_white: Bool, second_white: Bool, x: U32, y: U32, bits: Nat}

def planes(s: Layout) -> Nat:
  match s:
    case Layout{_, _, _, _, _, _, 13n}: 22n
    case Layout{_, _, _, _, _, _, +b}: Nat.add(12n, b)

def fields(s: Layout) -> Nat:
  match s:
    case Layout{_, _, _, _, _, _, b}: b

def kings(a: U32, b: U32) -> U32: U32.or(U32.shln(a, 6n), b)

def triangular(+r: U32) -> U32:
  U32.shr(U32.mul(r, U32.inc(r)))

# The preceding white king rows have lengths 33 + 55*i. On a row
# the first file contributes 58 squares, subsequent files 55. Subtract
# from the black king ordinal the number of adjacent squares before it.
def group(+a: U32, +b: U32) -> U32:
  +r = G.rank(a)
  +f = G.file(a)
  +y = G.rank(b)
  +row = U32.shr(U32.mul(r, U32.add(11, U32.mul(55, r))))
  +col = U32.add(U32.mul(55, f), G.choose(U32.is_zero(f), 0, 3))
  +h = U32.min(3, U32.sub(U32.max(U32.inc(y), r), r))
  +d = G.choose(U32.is_zero(r), 3, triangular(h))
  +u = U32.add(b, 15)
  +rows = U32.min(3, U32.shrn(U32.sub(U32.max(u, a), a), 3n))
  +removed = U32.mul(rows, G.choose(U32.is_zero(f), 2, 3))
  U32.add(U32.add(row, col), G.choose(U32.is_eq(f, r),
    U32.sub(U32.add(triangular(y), G.file(b)), d), U32.sub(b, removed)))

def transpose(+a: U32, +b: U32) -> Bool:
  U32.is_lt(G.rank(a), G.file(a)) ||
    (U32.is_eq(G.rank(a), G.file(a)) && U32.is_lt(G.rank(b), G.file(b)))

def direct(+a: U32, b: U32) -> Bool: U32.is_lt(a, 32) && Bool.not(transpose(a, b))

def turn(+a: U32, +b: U32) -> U32:
  +m = U32.or(G.choose(U32.is_ne(U32.and(a, 4), 0), 7, 0), G.choose(U32.is_ge(a, 32), 56, 0))
  U32.or(m, G.choose(transpose(U32.xor(a, m), U32.xor(b, m)), 64, 0))

def exchange(on: Bool, +a: U32) -> U32:
  G.choose(on, U32.or(U32.shln(G.file(a), 3n), G.rank(a)), a)

def apply(+t: U32, s: U32) -> U32: exchange(U32.is_ge(t, 64), U32.xor(U32.and(t, 63), s))

def pair(+t: U32, +a: U32, +b: U32, +x: U32, +y: U32, w: U32) -> U32:
  +g = group(apply(t, a), apply(t, b))
  U32.or(U32.shln(g, 13n), U32.or(U32.shln(apply(t, x), 7n), U32.or(U32.shl(apply(t, y)), w)))

def address(bits: Nat, +a: U32, +b: U32, x: U32, y: U32, w: U32) -> U32:
  match bits:
    case 13n: pair(turn(a, b), a, b, x, y, w)
    case 7n: U32.or(U32.shln(kings(a, b), 7n), U32.or(U32.shl(x), w))
    case _: U32.or(U32.shl(kings(a, b)), w)

# Precompute inverse king transitions from the forward moves. This keeps
# distinct moves when two neighboring squares have the same representative.
def base(g: U32) -> U32: U32.add(17408, U32.shln(g, 5n))

def append(+i: U32, link: U32, v: Array<U32> & U32) -> Array<U32>:
  (a, +n) = v
  a[i] <- U32.inc(n)
  a[U32.add(i, U32.inc(n))] <- link
  a

def record(valid: Bool, +s: U32, +t: U32, g: U32, +w: U32, a: Array<U32>) -> Array<U32>:
  match valid:
    case False{}: a
    case True{}:
      +m = turn(s, t)
      +child = group(apply(m, s), apply(m, t))
      +block = U32.add(base(child), U32.shln(w, 4n))
      # Repeat the inverse reflection in both officer fields. Bit 31
      # selects whether to transpose their squares before the XOR.
      swap = U32.shln(U32.and(m,64),25n)
      mask = U32.mul(U32.and(m,63),130)
      +link = U32.or(swap,U32.or(U32.shln(g,13n),U32.or(mask,w)))
      append(block, link, a[block])

def moves(n: Nat, +s: U32, +t: U32, +g: U32, a: Array<U32>) -> Array<U32>:
  match n:
    case 0n: a
    case 1n++j:
      +d = U32.from_nat(j)
      +x = G.far(d, s)
      +y = G.far(d, t)
      b = record(Bool.not(x) && y && U32.is_ne(s, d), d, t, g, 1, a)
      moves(j, s, t, g, record(Bool.not(y) && x && U32.is_ne(t, d), s, d, g, 0, b))

def seed(valid: Bool, +s: U32, +t: U32, a: Array<U32>) -> Array<U32>:
  match valid:
    case False{}: a
    case True{}:
      +g = group(s, t)
      a[U32.add(base(g), 15)] <- kings(s, t)
      moves(64n, s, t, g, a)

def groups(n: Nat, a: Array<U32>) -> Array<U32>:
  match n:
    case 0n: a
    case 1n++j:
      +k = U32.from_nat(j)
      +s = U32.shrn(k, 6n)
      +t = U32.and(k, 63)
      groups(j, seed(direct(s, t) && G.far(s, t), s, t, a))

def prepare(bits: Nat, a: Array<U32>) -> Array<U32>:
  match bits:
    case 13n: groups(2048n, a)
    case _: a

def geometry(bits: Nat) -> Array<U32>: prepare(bits, G.geometry())

def coordinates(bits: Nat, +g: U32, a: Array<U32>) -> Array<U32> & U32:
  match bits:
    case 13n: a[U32.add(base(g), 15)]
    case _: (a, g)
