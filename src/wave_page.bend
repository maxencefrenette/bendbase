import Base
import ../laws/laws.bend as L
import ./clock_profile.bend as P
import ./wave_geometry.bend as G
import ./wave_index.bend as W
import ./wave_mask.bend as Mask

# Sixteen clock-zero scores per word. The three layouts have 9, 15 or
# 18 word-address bits. Identical words share a constant subtree.
type Size is Data:
  Kings{}
  Mobile{}
  Pair{}

def depth(size: Size) -> Nat:
  match size:
    case Kings{}: 9n
    case Mobile{}: 15n
    case Pair{}: 18n

def index(size: Size, k: U32) -> U32:
  match size:
    case Kings{}: U32.and(511, k)
    case Mobile{}: U32.and(32767, k)
    case Pair{}: U32.and(262143, k)

type Page is Data:
  WordOf{bits: U32}
  Octet{a: Page, b: Page, c: Page, d: Page, e: Page, f: Page, g: Page, h: Page}
  Rank{a: U32, b: U32, c: U32, d: U32, e: U32, f: U32, g: U32, h: U32}
  White{a: U32, b: U32, c: U32, d: U32}
  Black{a: U32, b: U32, c: U32, d: U32}
  WhiteMove{a: U32, b: U32}
  WhiteForces{a: U32, b: U32}
  BlackForces{a: U32, b: U32, c: U32, d: U32}
  BlackWinOrDraw{a: U32, b: U32}
  BlackToMove{a: U32, b: U32}
  WhiteToMove{a: U32, b: U32}
  FirstMove{a: U32, b: U32, c: U32, d: U32}
  Constants{codes: U32}
  Guarded{layout: W.Layout, root: Page}

# The low bit chooses one of two interleaved words. A one-sided
# position needs one bit per outcome, with the turn determining its sign.
def rotate(+x: U32) -> U32: U32.or(U32.shln(x,2n),U32.shrn(x,30n))

def unpack(+x: U32, odd: Bool, mask: U32) -> U32:
  U32.and(mask,G.choose(odd,U32.or(U32.shrn(x,2n),U32.shln(x,30n)),x))

def narrow(a: U32, b: U32, c: U32, d: U32, +k: U32, mask: U32) -> U32:
  +odd = U32.is_ne(U32.and(k,1),0)
  +which = U32.is_ne(U32.and(k,2),0)
  unpack(G.choose(U32.is_ne(U32.and(k,4),0),G.choose(which,d,c),G.choose(which,b,a)),odd,mask)

def select_word(a: U32, b: U32, c: U32, d: U32, +k: U32) -> U32:
  +high = U32.is_ne(U32.and(k,4),0)
  +right = U32.is_ne(U32.and(k,2),0)
  G.choose(high,G.choose(right,d,c),G.choose(right,b,a))

def single(a: U32, b: U32, +k: U32) -> U32:
  x = G.choose(U32.is_ne(U32.and(k,4),0),b,a)
  U32.and(U32.shrn(x,U32.to_nat(U32.and(k,3))),286331153)

def forced(+x: U32, k: U32) -> U32:
  y = G.choose(U32.is_zero(U32.and(k,1)),x,U32.shln(x,2n))
  U32.or(286331153,U32.and(3435973836,y))

def first_move(+x: U32, k: U32) -> U32:
  y = G.choose(U32.is_zero(U32.and(k,1)),x,U32.shr(x))
  U32.and(1431655765,y)

def bit(x: U32, flag: U32) -> Bool: U32.is_ne(U32.and(x, flag), 0)

def symbol(codes: U32, k: U32, n: Nat) -> U32:
  place = U32.shln(U32.and(U32.shrn(k,n),7),2n)
  U32.and(U32.shrn(codes,U32.to_nat(place)),15)

def fetch(t: Page, n: Nat, +k: U32, high: Bool, mid: Bool, low: Bool) -> U32:
  match t high mid low:
    case WordOf{v} _ _ _: v
    case Rank{a,b,c,d,e,f,g,h} _ _ _: G.choose(bit(k,1),select_word(b,d,f,h,k),select_word(a,c,e,g,k))
    case White{a,b,c,d} _ _ _: narrow(a,b,c,d,k,1717986918)
    case Black{a,b,c,d} _ _ _: narrow(a,b,c,d,k,2576980377)
    case WhiteMove{a,b} _ _ _: U32.shln(single(a,b,k),2n)
    case WhiteForces{a,b} _ _ _: U32.or(1145324612,U32.shl(single(a,b,k)))
    case BlackForces{a,b,c,d} _ _ _: forced(select_word(a,b,c,d,k),k)
    case BlackWinOrDraw{a,b} _ _ _: U32.or(286331153,U32.shln(single(a,b,k),3n))
    case BlackToMove{a,b} _ _ _: U32.xor(1431655765,U32.mul(single(a,b,k),3))
    case WhiteToMove{a,b} _ _ _: U32.xor(1431655765,U32.mul(single(a,b,k),12))
    case FirstMove{a,b,c,d} _ _ _: first_move(select_word(a,b,c,d,k),k)
    case Constants{codes} _ _ _: U32.mul(286331153,symbol(codes,k,n))
    case Guarded{_,_} _ _ _: 0
    case Octet{a, _, _, _, _, _, _, _} False{} False{} False{}:
      +s = Nat.sub(n, 3n)
      +v = U32.shrn(k, s)
      fetch(a, s, k, bit(v, 4), bit(v, 2), bit(v, 1))
    case Octet{_, b, _, _, _, _, _, _} False{} False{} True{}:
      +s = Nat.sub(n, 3n)
      +v = U32.shrn(k, s)
      fetch(b, s, k, bit(v, 4), bit(v, 2), bit(v, 1))
    case Octet{_, _, c, _, _, _, _, _} False{} True{} False{}:
      +s = Nat.sub(n, 3n)
      +v = U32.shrn(k, s)
      fetch(c, s, k, bit(v, 4), bit(v, 2), bit(v, 1))
    case Octet{_, _, _, d, _, _, _, _} False{} True{} True{}:
      +s = Nat.sub(n, 3n)
      +v = U32.shrn(k, s)
      fetch(d, s, k, bit(v, 4), bit(v, 2), bit(v, 1))
    case Octet{_, _, _, _, e, _, _, _} True{} False{} False{}:
      +s = Nat.sub(n, 3n)
      +v = U32.shrn(k, s)
      fetch(e, s, k, bit(v, 4), bit(v, 2), bit(v, 1))
    case Octet{_, _, _, _, _, f, _, _} True{} False{} True{}:
      +s = Nat.sub(n, 3n)
      +v = U32.shrn(k, s)
      fetch(f, s, k, bit(v, 4), bit(v, 2), bit(v, 1))
    case Octet{_, _, _, _, _, _, g, _} True{} True{} False{}:
      +s = Nat.sub(n, 3n)
      +v = U32.shrn(k, s)
      fetch(g, s, k, bit(v, 4), bit(v, 2), bit(v, 1))
    case Octet{_, _, _, _, _, _, _, h} True{} True{} True{}:
      +s = Nat.sub(n, 3n)
      +v = U32.shrn(k, s)
      fetch(h, s, k, bit(v, 4), bit(v, 2), bit(v, 1))

def stored(+size: Size, t: Page, +k: U32) -> U32:
  +s = Nat.sub(depth(size), 3n)
  +v = U32.shrn(k, s)
  fetch(t, s, k, bit(v, 4), bit(v, 2), bit(v, 1))

def word(size: Size, t: Page, +k: U32) -> U32:
  match t:
    case Guarded{s,p}: U32.or(stored(size,p,k),Mask.mask(s,k))
    case _: stored(size,t,k)

def select(a: Bool, b: Bool) -> U32: U32.or(G.choose(a, 2, 0), G.choose(b, 1, 0))
def lane(+k: U32) -> U32: select(bit(k, 2), bit(k, 1))
def column(+k: U32) -> U32: select(bit(k, 8), bit(k, 4))
def cell(i: U32, j: U32) -> U32: U32.or(U32.shln(i, 2n), j)
def place(k: U32, offset: U32) -> U32: U32.and(U32.shrn(k, U32.to_nat(U32.shln(offset, 3n))), 255)

def score(x: U32) -> L.WDL:
  match x:
    case 1: L.Win{}
    case 2: L.Loss{}
    case _: L.Draw{}

def bits(v: U32, j: U32, r: U32) -> U32:
  U32.and(U32.shrn(v, U32.to_nat(U32.shl(cell(j, r)))), 3)

def at(v: U32, j: U32, r: U32) -> L.WDL: score(bits(v,j,r))

def raw(+size: Size, t: Page, +k: U32) -> U32:
  bits(word(size, t, index(size, U32.shrn(k, 4n))), column(k), lane(k))

def read(+size: Size, t: Page, +k: U32) -> L.WDL:
  at(word(size, t, index(size, U32.shrn(k, 4n))), column(k), lane(k))

def distance(on: Bool, +v: U32, win: Bool) -> P.Profile:
  match on win:
    case False{} _: P.Drawn{}
    case True{} True{}: P.WinIn{U32.to_nat(U32.shr(U32.sub(v, 56)))}
    case True{} False{}: P.LossIn{U32.to_nat(U32.shr(U32.sub(v, 56)))}

def profile(+v: U32) -> P.Profile: distance(U32.is_ge(v, 56), v, bit(v, 1))

def location(size: Size, +k: U32) -> U32: cell(index(size, U32.shrn(k, 4n)), column(k))

def decoded(k: U32, v: Array<U32> & U32) -> Array<U32> & P.Profile:
  (a, x) = v
  (a, profile(place(x, lane(k))))

def lookup(size: Size, +k: U32, a: Array<U32>) -> Array<U32> & P.Profile:
  decoded(k, a[location(size, k)])

def code(+x: U32) -> U32:
  G.choose(U32.is_lt(x, 56), G.choose(U32.is_zero(x),3,0), G.choose(bit(x, 1), 1, 2))

def pack(+v: U32) -> U32:
  U32.or(U32.or(code(place(v, 0)), U32.shln(code(place(v, 1)), 2n)),
    U32.or(U32.shln(code(place(v, 2)), 4n), U32.shln(code(place(v, 3)), 6n)))

def last(low: U32, v: Array<U32> & U32) -> Array<U32> & Page:
  (a, x) = v
  (a, WordOf{U32.or(low, U32.shln(pack(x), 24n))})

def third(k: U32, low: U32, v: Array<U32> & U32) -> Array<U32> & Page:
  (a, x) = v
  last(U32.or(low, U32.shln(pack(x), 16n)), a[cell(k, 3)])

def second(+k: U32, low: U32, v: Array<U32> & U32) -> Array<U32> & Page:
  (a, x) = v
  third(k, U32.or(low, U32.shln(pack(x), 8n)), a[cell(k, 2)])

def first(+k: U32, v: Array<U32> & U32) -> Array<U32> & Page:
  (a, x) = v
  second(k, pack(x), a[cell(k, 1)])

def same(v: U32, t: Page) -> Bool:
  match t:
    case WordOf{x}: U32.is_eq(v, x)
    case _: False{}

def merge(on: Bool, a: Page, b: Page, c: Page, d: Page, e: Page, f: Page, g: Page, h: Page) -> Page:
  match on:
    case True{}: a
    case False{}: Octet{a,b,c,d,e,f,g,h}

def eight(+a: Page, +b: Page, +c: Page, +d: Page, +e: Page, +f: Page, +g: Page, +h: Page) -> Page:
  match a:
    case WordOf{+x}:
      ok = same(x,b) && same(x,c) && same(x,d) && same(x,e) && same(x,f) && same(x,g) && same(x,h)
      merge(ok,a,b,c,d,e,f,g,h)
    case _: Octet{a,b,c,d,e,f,g,h}

# Keep at most seven preceding siblings while assembling each octet.
type Partial is Data:
  Start{}
  Next{value: Page, prev: Partial}

def join(a: Page, b: Partial) -> Page:
  match b:
    case Next{g, Next{f, Next{e, Next{d, Next{c, Next{y, Next{x, Start{}}}}}}}}: eight(x,y,c,d,e,f,g,a)
    case _: a

def link(xs: Partial, v: Array<U32> & Page) -> Array<U32> & Partial:
  (a, t) = v
  (a, Next{t, xs})

def finish(xs: Partial) -> Page:
  match xs:
    case Next{p, rest}: join(p, rest)
    case Start{}: WordOf{0}

def next(r: Array<U32> & Partial) -> Array<U32> & Page:
  (a, xs) = r
  (a, finish(xs))


def grow(n: Nat, +base: U32, state: Array<U32> & Partial) -> Array<U32> & Partial:
  match n:
    case 0n:
      (a, xs) = state
      link(xs, first(base, a[cell(base, 0)]))
    case 1n++j:
      (a, xs) = state
      +k = U32.shln(base, 3n)
      t0 = grow(j, k, (a, Start{}))
      t1 = grow(j, U32.or(k, 1), t0)
      t2 = grow(j, U32.or(k, 2), t1)
      t3 = grow(j, U32.or(k, 3), t2)
      t4 = grow(j, U32.or(k, 4), t3)
      t5 = grow(j, U32.or(k, 5), t4)
      t6 = grow(j, U32.or(k, 6), t5)
      t7 = grow(j, U32.or(k, 7), t6)
      link(xs, next(t7))

def levels(s: Size) -> Nat:
  match s:
    case Kings{}: 3n
    case Mobile{}: 5n
    case Pair{}: 6n

def build(s: Size, a: Array<U32>) -> Array<U32> & Page: next(grow(levels(s), 0, (a, Start{})))
