import Base
import ./wave_geometry.bend as G
import ./wave_index.bend as I
import ./wave_seed.bend as S

# Each wave is a bit set. Every bit is visited only when a distance has
# been established, so no adjacency list or queue of board objects is kept.
def shift(k: U32) -> Nat: U32.to_nat(U32.shln(U32.and(k, 3), 3n))

def byte(word: U32, k: U32) -> U32: U32.and(U32.shrn(word, shift(k)), 255)

# A predecessor can already be settled, unreachable, or protected by
# a drawn reset. Don't write its cache line again in those cases.
def update(active: Bool, winning: Bool, +old: U32, +k: U32, next: U32, word: U32, g: Array<U32>, a: Array<U32>, m: Array<U32>) -> S.Work:
  match active:
    case False{}: S.Work{g,a,m}
    case True{}:
      +mark = winning || U32.is_eq(old,2)
      +v = G.choose(mark,next,U32.sub(old,1))
      a[U32.shrn(k,2n)] <- U32.xor(word,U32.shln(U32.xor(old,v),shift(k)))
      S.Work{g,a,S.signal(mark,k,1,m)}

def emit(+k: U32, +next: U32, g: Array<U32>, m: Array<U32>, read: Array<U32> & U32) -> S.Work:
  (a,+word) = read
  +old = byte(word,k)
  +winning = U32.is_ne(U32.and(next,1),0)
  active = U32.is_lt(old,56) && U32.is_gt(old,G.choose(winning,0,1))
  update(active,winning,old,k,next,word,g,a,m)

def visit(+k: U32, next: U32, work: S.Work) -> S.Work:
  S.Work{g, a, m} = work
  emit(k, next, g, m, a[U32.shrn(k, 2n)])

def targets(n: Nat, +bits: U32, +base: U32, +off: Nat, +next: U32, work: S.Work) -> S.Work:
  match n bits:
    case 0n _: work
    case _ 0: work
    case 1n+j _:
      +d = U32.from_nat(U32.ctz(bits))
      +key = U32.or(base, U32.shln(d, off))
      targets(j, U32.and(bits, U32.sub(bits, 1)), base, off, next, visit(key, next, work))

def mask(+base: U32, +off: Nat, +next: U32, a: Array<U32>, m: Array<U32>, v: Array<U32> & G.Mask) -> S.Work:
  (g, hit) = v
  G.Mask{x, y} = hit
  l = targets(32n, x, base, off, next, S.Work{g, a, m})
  targets(32n, y, U32.or(base, U32.shln(32, off)), off, next, l)

def last(+slide: Bool, s: U32, +other: U32, base: U32, off: Nat, next: U32, a: Array<U32>, m: Array<U32>, v: Array<U32> & G.Mask) -> S.Work:
  (g, hit) = v
  mask(base, off, next, a, m, G.trim(slide && U32.is_lt(other, 64), g, hit, s, other))

def black(+slide: Bool, +s: U32, other: U32, b: U32, base: U32, off: Nat, next: U32, a: Array<U32>, m: Array<U32>, v: Array<U32> & G.Mask) -> S.Work:
  (g, hit) = v
  last(slide, s, other, base, off, next, a, m, G.trim(slide, g, hit, s, b))

def white(+slide: Bool, +s: U32, other: U32, w: U32, b: U32, base: U32, off: Nat, next: U32, a: Array<U32>, m: Array<U32>, v: Array<U32> & G.Mask) -> S.Work:
  (g, hit) = v
  black(slide, s, other, b, base, off, next, a, m, G.trim(slide, g, hit, s, w))

def man(on: Bool, +kind: U32, +s: U32, other: U32, w: U32, b: U32, +k: U32, +off: Nat, next: U32, work: S.Work) -> S.Work:
  match on work:
    case False{} _: work
    case True{} S.Work{g, a, m}:
      +base = U32.and(k, U32.not(U32.shln(63, off)))
      white(G.slider(kind), s, other, w, b, base, off, next, a, m, G.attacks(g, kind, s))

# Each predecessor uses one of the same two officer arrangements.
# Transpose once per position, then apply the stored reflection.
def origin(+link: U32, plain: U32, transposed: U32) -> U32:
  pair = G.choose(U32.is_ge(link,2147483648),transposed,plain)
  U32.xor(U32.and(link,2147483647),pair)

def incoming(plain: U32, transposed: U32, next: U32, a: Array<U32>, m: Array<U32>, v: Array<U32> & U32) -> S.Work:
  (g, link) = v
  visit(origin(link, plain, transposed), next, S.Work{g, a, m})

def links(n: Nat, +base: U32, +plain: U32, +transposed: U32, +next: U32, work: S.Work) -> S.Work:
  match n work:
    case 0n _: work
    case 1n++j S.Work{g, a, m}:
      prior = incoming(plain, transposed, next, a, m, g[U32.add(base, U32.from_nat(n))])
      links(j, base, plain, transposed, next, prior)

def royal(base: U32, +k: U32, next: U32, a: Array<U32>, m: Array<U32>, v: Array<U32> & U32) -> S.Work:
  (g, n) = v
  plain = U32.and(k,8190)
  transposed = U32.or(U32.shln(U32.and(k,910),3n),U32.and(U32.shrn(k,3n),910))
  links(U32.to_nat(n), base, plain, transposed, next, S.Work{g, a, m})

# Within a pawn slice a king step is a constant stride in the label
# array. Visit the two adjacent files on this rank and all three files
# on each adjacent rank. Unused slots have the zero label.
def neighbor(on: Bool, k: U32, next: U32, work: S.Work) -> S.Work:
  match on:
    case False{}: work
    case True{}: visit(k, next, work)

def sides(+k: U32, +d: U32, left: Bool, right: Bool, +next: U32, work: S.Work) -> S.Work:
  first = neighbor(left, U32.sub(k, d), next, work)
  neighbor(right, U32.add(k, d), next, first)

def adjacent(on: Bool, +k: U32, d: U32, left: Bool, right: Bool, +next: U32, work: S.Work) -> S.Work:
  match on:
    case False{}: work
    case True{}: sides(k, d, left, right, next, visit(k, next, work))

def nearby(+k: U32, off: Nat, +s: U32, +next: U32, work: S.Work) -> S.Work:
  +d = U32.shln(1, off)
  +row = U32.shln(d, 3n)
  +left = U32.is_ne(G.file(s), 0)
  +right = U32.is_ne(G.file(s), 7)
  first = adjacent(U32.is_ge(s, 8), U32.sub(k, row), d, left, right, next, work)
  mid = sides(k, d, left, right, next, first)
  adjacent(U32.is_lt(s, 56), U32.add(k, row), d, left, right, next, mid)

def route(+bits: Nat, +k: U32, +turn: U32, a: U32, b: U32, next: U32, g: Array<U32>, labels: Array<U32>, m: Array<U32>) -> S.Work:
  match bits:
    case 13n:
      +base = U32.add(I.base(U32.shrn(k, 13n)), U32.shln(turn, 4n))
      royal(base, k, next, labels, m, g[base])
    case _:
      +moving = U32.is_ne(turn, 0)
      +off = U32.to_nat(U32.add(U32.from_nat(bits), G.choose(moving, 6, 0)))
      nearby(k, off, G.choose(moving, a, b), next, S.Work{g, labels, m})

def king(bits: Nat, +k: U32, +turn: U32, a: U32, b: U32, next: U32, work: S.Work) -> S.Work:
  S.Work{g, labels, m} = work
  route(bits, k, turn, a, b, next, g, labels, m)

def layout(+s: I.Layout, +k: U32, +next: U32, labels: Array<U32>, m: Array<U32>, v: Array<U32> & U32) -> S.Work:
  I.Layout{+tx, +ty, wx, wy, fx, fy, +bits} = s
  (g, +pair) = v
  +w = U32.is_ne(U32.and(k, 1), 0)
  +a = U32.shrn(pair, 6n)
  +b = U32.and(pair, 63)
  +x = S.x_square(bits, k, fx)
  +y = S.y_square(bits, k, fy)
  +shift_x = U32.to_nat(G.choose(Nat.is_eq(bits, 13n), 7, 1))
  first = man(G.officer(tx) && Bool.not(Bool.xor(w, wx)), tx, x, y, a, b, k, shift_x, next, S.Work{g, labels, m})
  second = man(G.officer(ty) && Bool.not(Bool.xor(w, wy)), ty, y, x, a, b, k, 1n, next, first)
  king(bits, k, U32.and(k, 1), a, b, next, second)


# The same bitset holds this round and the next. A newly settled
# position can be in a block we have not reached yet. Its distance
# identifies it as belonging to the next round, so retain that bit.
def dispatch(now: Bool, +s: I.Layout, +k: U32, v: U32, g: Array<U32>, a: Array<U32>, m: Array<U32>) -> S.Work:
  match now:
    case False{}: S.Work{g,a,S.signal(True{},k,1,m)}
    case True{}:
      +next = U32.add(2,U32.xor(v,1))
      +bits = I.fields(s)
      layout(s,U32.xor(k,1),next,a,m,I.coordinates(bits,U32.shrn(k,bits),g))

def parent(s: I.Layout, +k: U32, level: U32, g: Array<U32>, m: Array<U32>, row: Array<U32> & U32) -> S.Work:
  (a,word) = row
  +v = byte(word,k)
  dispatch(U32.is_eq(U32.and(v,254),level),s,k,v,g,a,m)

def propagate(s: I.Layout, +k: U32, level: U32, work: S.Work) -> S.Work:
  S.Work{g,a,m} = work
  parent(s,k,level,g,m,a[U32.shrn(k,2n)])

def word(n: Nat, +bits: U32, +base: U32, +s: I.Layout, +level: U32, work: S.Work) -> S.Work:
  match n bits:
    case 0n _: work
    case _ 0: work
    case 1n+j _:
      +k = U32.or(base,U32.from_nat(U32.ctz(bits)))
      word(j,U32.and(bits,U32.sub(bits,1)),base,s,level,propagate(s,k,level,work))

type Pass is Type:
  Sweep{work: S.Work, seen: Bool}

def process(s: I.Layout, base: U32, level: U32, g: Array<U32>, a: Array<U32>, seen: Bool, row: Array<U32> & U32) -> Pass:
  (m,+bits) = row
  Sweep{word(32n,bits,base,s,level,S.Work{g,a,m}),seen || U32.is_ne(bits,0)}

def blocks(n: Nat, +s: I.Layout, +level: U32, pass: Pass) -> Pass:
  match n pass:
    case 0n _: pass
    case 1n++j Sweep{S.Work{g,a,m},seen}:
      +i = U32.from_nat(j)
      blocks(j,s,level,process(s,U32.shln(i,5n),level,g,a,seen,Array.swap(U32,m,i,0)))

def rounds(n: Nat, +s: I.Layout, +size: Nat, +level: U32, pass: Pass) -> S.Work:
  match n pass:
    case 0n Sweep{work,_}: work
    case 1n+_ Sweep{work,False{}}: work
    case 1n+j Sweep{work,True{}}:
      rounds(j,s,size,U32.add(level,2),blocks(size,s,level,Sweep{work,False{}}))

def labels(work: S.Work) -> Array<U32>:
  S.Work{_, a, _} = work
  a

def solve(+s: I.Layout, work: S.Work) -> Array<U32>:
  +width = Nat.sub(I.planes(s), 5n)
  +size = U32.to_nat(U32.shln(1, width))
  labels(rounds(99n,s,size,56,Sweep{work,True{}}))

def generate(~C: Data, ~rate: C -> S.Reset -> U32, stock: C, +s: I.Layout) -> Array<U32>:
  solve(s, S.start(~C, ~rate, stock, s, I.geometry(I.fields(s))))
