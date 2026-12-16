import Base
import ./wave_geometry.bend as G
import ./wave_index.bend as I

# The low codes describe the moves still open. Zero is an unused slot.
# 1 cannot lose; 2..55 count quiet replies plus one. Settled labels start
# at 56, even for a loss, odd for a win, with two codes per quiet ply.
# The two queens in KQQvK can have more than 54 quiet moves.
# Leave these high-degree nodes open for a winning continuation
# without letting the reply count collide with a resolved score.
def replies(+n: U32) -> U32: G.choose(U32.is_ge(n,55),1,U32.inc(n))

def label(on: Bool, check: Bool, +n: U32, +reset: U32) -> U32:
  match on:
    case False{}: 0
    case True{}:
      +empty = G.choose(check || U32.is_eq(reset, 1), 56, 1)
      G.choose(U32.is_eq(reset, 3), 57, G.choose(U32.is_eq(reset, 2), 1,
        G.choose(U32.is_zero(n), empty, replies(n))))

# A reset is classified from the mover's perspective, from 1 (loss)
# through 3 (win). Zero means that the move was unavailable.
type Reset is Data:
  Capture{kind: U32, a: U32, b: U32, s: U32, owner: Bool, turn: Bool}
  Advance{first: Bool, a: U32, b: U32, x: U32, y: U32, double: Bool}

def capture(~C: Data, ~rate: C -> Reset -> U32, on: Bool, stock: C, t: U32, a: U32, b: U32, s: U32, owner: Bool, turn: Bool) -> U32:
  match on:
    case False{}: 0
    case True{}: rate(stock, Capture{t, a, b, s, owner, turn})

def push(~C: Data, ~rate: C -> Reset -> U32, on: Bool, stock: C, +first: Bool, a: U32, b: U32, +s: U32, +t: U32, double: Bool) -> U32:
  match on:
    case False{}: 0
    case True{}: rate(stock, Advance{first, a, b, G.choose(first, s, t), G.choose(first, t, s), double})

def pawn(~C: Data, ~rate: C -> Reset -> U32, live: Bool, +stock: C, +first: Bool, +a: U32, +b: U32,
    +x: U32, +y: U32, +w: Bool, +path: G.Mask) -> U32:
  match live:
    case False{}: 0
    case True{}:
      +step = G.choose(w, 8, 4294967288)
      +one = U32.add(x, step)
      +two = U32.add(one, step)
      +empty = U32.is_ne(one, a) && U32.is_ne(one, b) && U32.is_ne(one, y)
      +twice = empty && U32.is_eq(G.rank(x), G.choose(w, 1, 6)) && G.contains(path, two)
      +single = push(~C, ~rate, empty && G.contains(path, one), stock, first, a, b, one, y, False{})
      U32.max(single, push(~C, ~rate, twice && U32.is_ne(single, 3), stock, first, a, b, two, y, True{}))

# Lift the enemy king for attacks on its possible destinations. Lift the
# other man too to detect whether moving it could expose a slider.
type Reach is Data:
  Reach{loose: G.Mask, threat: G.Mask, targets: G.Mask}

def final(loose: G.Mask, threat: G.Mask, v: Array<U32> & G.Mask) -> Array<U32> & Reach:
  (g, hits) = v
  (g, Reach{loose, threat, hits})

def full(slide: Bool, s: U32, king: U32, free: G.Mask, v: Array<U32> & G.Mask) -> Array<U32> & Reach:
  (g, +m) = v
  final(free, m, G.trim(slide, g, m, s, king))

def threats(+slide: Bool, +s: U32, +other: U32, king: U32, v: Array<U32> & G.Mask) -> Array<U32> & Reach:
  (g, +m) = v
  full(slide, s, king, m, G.trim(slide && U32.is_lt(other, 64), g, m, s, other))

def guard(+slide: Bool, +s: U32, other: U32, own: U32, king: U32, v: Array<U32> & G.Mask) -> Array<U32> & Reach:
  (g, m) = v
  threats(slide, s, other, king, G.trim(slide, g, m, s, own))

def reach(g: Array<U32>, +kind: U32, +s: U32, other: U32, +a: U32, +b: U32, +w: Bool) -> Array<U32> & Reach:
  guard(G.slider(kind), s, other, G.choose(w, a, b), G.choose(w, b, a), G.attacks(g, kind, s))

def any() -> G.Mask: G.Mask{4294967295, 4294967295}

def pawn_kind(+t: U32) -> Bool: U32.is_eq(t, 5) || U32.is_eq(t, 6)

def quiet(+t: U32, hits: G.Mask, clear: G.Mask) -> U32:
  G.choose(G.officer(t), G.count(G.overlap(hits, clear)), 0)

def allied(~C: Data, ~rate: C -> Reset -> U32, +stock: C, +w: Bool, +tx: U32, +ty: U32,
    +a: U32, +b: U32, +x: U32, +y: U32, our: G.Mask, enemy: G.Mask, +free: G.Mask,
    px: Reach, py: Reach) -> U32:
  Reach{_, hx, mx} = px
  Reach{_, hy, my} = py
  +attacked = G.joined(hx, hy)
  +check = G.contains(attacked, G.choose(w, b, a))
  +safe = G.remove(enemy, attacked)
  +take_x = capture(~C, ~rate, U32.is_lt(x, 64) && G.contains(safe, x), stock, ty,
    G.choose(w, a, x), G.choose(w, x, b), y, w, w)
  +take_y = capture(~C, ~rate, U32.is_lt(y, 64) && G.contains(safe, y), stock, tx,
    G.choose(w, a, y), G.choose(w, y, b), x, w, w)
  +bare = label(True{}, check, G.count(G.overlap(safe, free)), U32.max(take_x, take_y))
  +one = pawn(~C, ~rate, pawn_kind(tx) && Bool.not(check), stock, True{}, a, b, x, y, w, free)
  +two = pawn(~C, ~rate, pawn_kind(ty) && Bool.not(check) && U32.is_ne(one, 3), stock, False{}, a, b, y, x, w, free)
  +n = U32.add(G.count(G.overlap(our, free)), U32.add(quiet(tx, mx, free), quiet(ty, my, free)))
  +both = label(Bool.not(check), False{}, n, U32.max(one, two))
  U32.or(G.choose(w, bare, both), U32.shln(G.choose(w, both, bare), 8n))

def split_side(~C: Data, ~rate: C -> Reset -> U32, +stock: C, +first: Bool, +w: Bool, +tx: U32,
    +a: U32, +b: U32, +x: U32, +y: U32, king: G.Mask, +free: G.Mask,
    px: Reach, py: Reach, path: G.Mask) -> U32:
  Reach{_, hx, +mx} = px
  Reach{_, +hy, _} = py
  +safe = G.remove(king, hy)
  +check = G.contains(hy, G.choose(w, a, b))
  +legal = Bool.not(G.contains(hx, G.choose(w, b, a)))
  +king_capture = capture(~C, ~rate, G.contains(safe, y), stock, tx,
    G.choose(w, y, a), G.choose(w, b, y), x, w, Bool.not(w))
  +piece_capture = capture(~C, ~rate, G.contains(mx, y), stock, tx, a, b, y, w, Bool.not(w))
  +open = G.overlap(free, path)
  advance = pawn(~C, ~rate, pawn_kind(tx) && legal && U32.is_ne(king_capture, 3) && U32.is_ne(piece_capture, 3), stock, first, a, b, x, y, w, open)
  +n = U32.add(G.count(G.overlap(safe, free)), quiet(tx, mx, open))
  label(legal, check, n, U32.max(advance, U32.max(king_capture, piece_capture)))

def loose(v: Reach) -> G.Mask:
  Reach{m, _, _} = v
  m

def second(~C: Data, ~rate: C -> Reset -> U32, stock: C, +w: Bool, ty: U32, a: U32, b: U32, x: U32, y: U32, king: G.Mask,
    free: G.Mask, px: Reach, py: Reach, +first: U32, v: Array<U32> & G.Mask) -> Array<U32> & U32:
  (g, path) = v
  +last = split_side(~C, ~rate, stock, False{}, Bool.not(w), ty, a, b, y, x, king, free, py, px, path)
  (g, U32.or(G.choose(w, last, first), U32.shln(G.choose(w, first, last), 8n)))

def first(~C: Data, ~rate: C -> Reset -> U32, +stock: C, +w: Bool, tx: U32, ty: U32,
    +a: U32, +b: U32, +x: U32, +y: U32, our: G.Mask, enemy: G.Mask, +free: G.Mask,
    +px: Reach, +py: Reach, v: Array<U32> & G.Mask) -> Array<U32> & U32:
  (g, path) = v
  +own = split_side(~C, ~rate, stock, True{}, w, tx, a, b, x, y, our, free, px, py, path)
  +k = G.choose(w, b, a)
  second(~C, ~rate, stock, w, ty, a, b, x, y, enemy, free, px, py, own, G.pin(G.contains(loose(px), k), g, any(), x, k))

def resolve(~C: Data, ~rate: C -> Reset -> U32, same: Bool, stock: C, w: Bool, tx: U32, ty: U32,
    a: U32, b: U32, x: U32, +y: U32, our: G.Mask, enemy: G.Mask, free: G.Mask, px: Reach, +py: Reach, +k: U32, g: Array<U32>) -> Array<U32> & U32:
  match same:
    case True{}: (g, allied(~C, ~rate, stock, w, tx, ty, a, b, x, y, our, enemy, free, px, py))
    case False{}: first(~C, ~rate, stock, w, tx, ty, a, b, x, y, our, enemy, free, px, py, G.pin(G.contains(loose(py), k), g, any(), y, k))

def sides(~C: Data, ~rate: C -> Reset -> U32, same: Bool, stock: C, +w: Bool, tx: U32, ty: U32,
    +a: U32, +b: U32, +x: U32, +y: U32, our: G.Mask, enemy: G.Mask, +px: Reach, v: Array<U32> & Reach) -> Array<U32> & U32:
  (g, +py) = v
  +free = G.remove(any(), G.joined(G.joined(G.square(a), G.square(b)), G.joined(G.square(x), G.square(y))))
  +k = G.choose(w, a, b)
  resolve(~C, ~rate, same, stock, w, tx, ty, a, b, x, y, our, enemy, free, px, py, k, g)


type Work is Type:
  Work{geometry: Array<U32>, labels: Array<U32>, wave: Array<U32>}

def marked(+i: U32, bits: U32, v: Array<U32> & U32) -> Array<U32>:
  (a, old) = v
  a[i] <- U32.or(old, bits)

def note(+a: U32, m: Array<U32>, bits: U32) -> Array<U32>:
  marked(a, bits, m[a])

def signal(on: Bool, +k: U32, bits: U32, m: Array<U32>) -> Array<U32>:
  match on:
    case False{}: m
    case True{}: note(U32.shrn(k, 5n), m, U32.shln(bits, U32.to_nat(U32.and(k, 31))))

def store(+k: U32, a: Array<U32>, m: Array<U32>, v: Array<U32> & U32) -> Work:
  (g, +pair) = v
  +bits = U32.or(G.choose(U32.is_ge(U32.and(pair, 255), 56), 1, 0), G.choose(U32.is_ge(pair, 14336), 2, 0))
  b = note(U32.shrn(k, 2n), a, U32.shln(pair, U32.to_nat(U32.shln(U32.and(k, 2), 3n))))
  Work{g, b, signal(U32.is_ne(bits, 0), k, bits, m)}

def other(~C: Data, ~rate: C -> Reset -> U32, stock: C, +u: Bool, +w: Bool, tx: U32, +ty: U32,
    +a: U32, +b: U32, +x: U32, +y: U32, +ka: G.Mask, +kb: G.Mask, v: Array<U32> & Reach) -> Array<U32> & U32:
  (g, px) = v
  sides(~C, ~rate, Bool.not(Bool.xor(u, w)), stock, u, tx, ty, a, b, x, y, G.select(u, ka, kb), G.select(u, kb, ka), px, reach(g, ty, y, x, a, b, w))

def cell(~C: Data, ~rate: C -> Reset -> U32, on: Bool, stock: C, +u: Bool, w: Bool, +tx: U32, ty: U32,
    +a: U32, +b: U32, +x: U32, +y: U32, ka: G.Mask, kb: G.Mask, k: U32, work: Work) -> Work:
  match on work:
    case False{} _: work
    case True{} Work{g, v, m}:
      store(k, v, m, other(~C, ~rate, stock, u, w, tx, ty, a, b, x, y, ka, kb, reach(g, tx, x, y, a, b, u)))

def x_square(n: Nat, +k: U32, fixed: U32) -> U32:
  match n:
    case 13n: U32.and(U32.shrn(k, 7n), 63)
    case 7n: U32.and(U32.shr(k), 63)
    case _: fixed

def y_square(n: Nat, k: U32, fixed: U32) -> U32:
  match n:
    case 13n: U32.and(U32.shr(k), 63)
    case _: fixed

def cells(~C: Data, ~rate: C -> Reset -> U32, n: Nat, +stock: C, +s: I.Layout, +a: U32, +b: U32, +ka: G.Mask, +kb: G.Mask, +base: U32, work: Work) -> Work:
  match n s:
    case 0n _: work
    case 1n++j I.Layout{tx, ty, u, w, fx, fy, +bits}:
      +k = U32.or(base, U32.shl(U32.from_nat(j)))
      +x = x_square(bits, k, fx)
      +y = y_square(bits, k, fy)
      +on = U32.is_ne(x, y) && U32.is_ne(x, a) && U32.is_ne(y, a) && U32.is_ne(x, b) && U32.is_ne(y, b)
      next = cell(~C, ~rate, on, stock, u, w, tx, ty, a, b, x, y, ka, kb, k, work)
      cells(~C, ~rate, j, stock, s, a, b, ka, kb, base, next)

def rows(~C: Data, ~rate: C -> Reset -> U32, stock: C, +s: I.Layout, a: U32, b: U32, base: U32, labels: Array<U32>, m: Array<U32>,
    +ka: G.Mask, v: Array<U32> & G.Mask) -> Work:
  (g, +kb) = v
  n = U32.to_nat(U32.shr(U32.shln(1, I.fields(s))))
  cells(~C, ~rate, n, stock, s, a, b, G.remove(ka, kb), G.remove(kb, ka), base, Work{g, labels, m})

def kings(~C: Data, ~rate: C -> Reset -> U32, stock: C, s: I.Layout, a: U32, +b: U32, base: U32, labels: Array<U32>, m: Array<U32>, v: Array<U32> & G.Mask) -> Work:
  (g, ka) = v
  rows(~C, ~rate, stock, s, a, b, base, labels, m, ka, G.attacks(g, 0, b))

def group(~C: Data, ~rate: C -> Reset -> U32, allowed: Bool, stock: C, s: I.Layout, +a: U32, b: U32, base: U32, work: Work) -> Work:
  match allowed work:
    case False{} _: work
    case True{} Work{g, labels, m}: kings(~C, ~rate, stock, s, a, b, base, labels, m, G.attacks(g, 0, a))

def prepare(~C: Data, ~rate: C -> Reset -> U32, n: Nat, +stock: C, +s: I.Layout, work: Work) -> Work:
  match n:
    case 0n: work
    case 1n++j:
      +a = U32.shrn(U32.from_nat(j), 6n)
      +b = U32.and(U32.from_nat(j), 63)
      +bits = I.fields(s)
      +octant = Nat.is_eq(bits, 13n)
      +on = G.far(a, b) && (Bool.not(octant) || I.direct(a, b))
      +index = G.choose(octant, I.group(a, b), U32.from_nat(j))
      prepare(~C, ~rate, j, stock, s, group(~C, ~rate, on, stock, s, a, b, U32.shln(index, bits), work))

def start(~C: Data, ~rate: C -> Reset -> U32, stock: C, +s: I.Layout, geometry: Array<U32>) -> Work:
  +n = I.planes(s)
  prepare(~C, ~rate, 4096n, stock, s, Work{geometry, Array.new(U32, Nat.sub(n, 2n), 0), Array.new(U32, Nat.sub(n, 5n), 0)})
