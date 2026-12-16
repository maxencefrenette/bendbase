import Base
import ./wave_geometry.bend as G
import ./wave_index.bend as W
import ./wave_mask.bend as Mask
import ./wave_page.bend as B

# Choose a representative result for the illegal squares in each row.
# The mask puts the holes back at read time, before the seal checks them.
def vote(+x: U32) -> U32:
  +y = U32.shr(x)
  +z = {286331153 : U32}
  +won = U32.from_nat(U32.popcount(U32.and(z,U32.and(x,U32.not(y)))))
  +lost = U32.from_nat(U32.popcount(U32.and(z,U32.and(y,U32.not(x)))))
  +draw = U32.from_nat(U32.popcount(U32.and(z,U32.not(U32.or(x,y)))))
  U32.or(U32.or(won,U32.shln(lost,8n)),U32.shln(draw,16n))

def winner(+v: U32) -> U32:
  +x = U32.and(v,255)
  +y = U32.and(U32.shrn(v,8n),255)
  +z = U32.shrn(v,16n)
  G.choose(U32.is_le(U32.max(x,y),z),0,G.choose(U32.is_gt(x,y),1,2))

def choice(a: U32, b: U32, c: U32, d: U32, e: U32, f: U32, g: U32, h: U32) -> U32:
  first = U32.add(U32.add(vote(a),vote(b)),U32.add(vote(c),vote(d)))
  last = U32.add(U32.add(vote(e),vote(f)),U32.add(vote(g),vote(h)))
  winner(U32.add(first,last))

def fill(+x: U32, +v: U32) -> U32:
  +holes = U32.mul(3,U32.and(1431655765,U32.and(x,U32.shr(x))))
  U32.or(U32.and(x,U32.not(holes)),U32.and(v,holes))

def pair(a: U32, b: U32) -> U32: U32.or(a,B.rotate(b))

def low(a: U32, b: U32) -> U32: U32.or(a,U32.shl(b))

def general(white: Bool, black: Bool, tempo: Bool, a: U32, b: U32, c: U32, d: U32, e: U32, f: U32, g: U32, h: U32) -> B.Page:
  match white black tempo:
    case True{} _ _: B.White{pair(a,b),pair(c,d),pair(e,f),pair(g,h)}
    case _ True{} _: B.Black{pair(a,b),pair(c,d),pair(e,f),pair(g,h)}
    case _ _ True{}: B.FirstMove{low(a,b),low(c,d),low(e,f),low(g,h)}
    # Keep the literal words when neither turn compresses.
    case _ _ _: B.Rank{a,b,c,d,e,f,g,h}

def four_bits(+offset: Nat, a: U32, b: U32, c: U32, d: U32) -> U32:
  +mask = {286331153 : U32}
  +u = U32.or(U32.and(U32.shrn(a,offset),mask),U32.shl(U32.and(U32.shrn(b,offset),mask)))
  +v = U32.or(U32.and(U32.shrn(c,offset),mask),U32.shl(U32.and(U32.shrn(d,offset),mask)))
  U32.or(u,U32.shln(v,2n))

def high(a: U32, b: U32) -> U32:
  U32.or(U32.and(a,3435973836),U32.shrn(U32.and(b,3435973836),2n))

# A constant turn needn't occupy a bit in every score. Check each
# constant bit independently, leaving the other bits unconstrained.
def nonzero(+a: U32, +b: U32) -> U32:
  U32.and(U32.or(a,U32.shr(a)),U32.or(b,U32.shr(b)))

# If neither turn can draw and one always wins, store a single bit
# per square. A fixed black win also permits a draw on White's turn.
def shape(white_only: Bool, white_wins: Bool, black_wins: Bool, held: Bool, always: Bool, +all: U32, a: U32, b: U32, c: U32, d: U32, e: U32, f: U32, g: U32, h: U32) -> B.Page:
  match white_only white_wins black_wins held always:
    case True{} _ _ _ _: B.WhiteMove{four_bits(2n,a,b,c,d),four_bits(2n,e,f,g,h)}
    case _ True{} _ _ _: B.WhiteForces{four_bits(1n,a,b,c,d),four_bits(1n,e,f,g,h)}
    case _ _ True{} True{} _: B.BlackWinOrDraw{four_bits(3n,a,b,c,d),four_bits(3n,e,f,g,h)}
    case _ _ True{} _ True{}: B.WhiteToMove{four_bits(3n,a,b,c,d),four_bits(3n,e,f,g,h)}
    case _ _ True{} _ _: B.BlackForces{high(a,b),high(c,d),high(e,f),high(g,h)}
    case _ _ _ _ True{}: B.BlackToMove{four_bits(1n,a,b,c,d),four_bits(1n,e,f,g,h)}
    case _ _ _ _ _: general(U32.is_zero(U32.and(all,2576980377)),U32.is_zero(U32.and(all,1717986918)),U32.is_zero(U32.and(all,2863311530)),a,b,c,d,e,f,g,h)

def compact(+all: U32, +common: U32, +a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +f: U32, +g: U32, +h: U32) -> B.Page:
  white_only = U32.is_zero(U32.and(all,3149642683))
  white_wins = U32.is_zero(U32.and(all,2576980377)) && U32.is_eq(U32.and(common,1145324612),1145324612)
  +black_wins = U32.is_zero(U32.and(all,572662306)) && U32.is_eq(U32.and(common,286331153),286331153)
  held = U32.is_zero(U32.and(all,1145324612))
  +decisive = U32.and(U32.and(nonzero(a,b),nonzero(c,d)),U32.and(nonzero(e,f),nonzero(g,h)))
  # Regular rows contain no 3 codes after filling the holes.
  white = U32.is_eq(U32.and(common,1145324612),1145324612)
  always = (white || black_wins) && U32.is_eq(U32.and(decisive,1431655765),1431655765)
  shape(white_only,white_wins,black_wins,held,always,all,a,b,c,d,e,f,g,h)

def row(single: Bool, +a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +f: U32, +g: U32, +h: U32) -> B.Page:
  match single:
    case True{}: B.WordOf{a}
    case False{}:
      +all = U32.or(U32.or(U32.or(a,b),U32.or(c,d)),U32.or(U32.or(e,f),U32.or(g,h)))
      common = U32.and(U32.and(U32.and(a,b),U32.and(c,d)),U32.and(U32.and(e,f),U32.and(g,h)))
      compact(all,common,a,b,c,d,e,f,g,h)

def packed(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +f: U32, +g: U32, +h: U32) -> B.Page:
  exact = U32.is_eq(a,b) && U32.is_eq(a,c) && U32.is_eq(a,d) && U32.is_eq(a,e) && U32.is_eq(a,f) && U32.is_eq(a,g) && U32.is_eq(a,h)
  row(exact,a,b,c,d,e,f,g,h)

def choose(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +f: U32, +g: U32, +h: U32) -> B.Page:
  x = choice(a,b,c,d,e,f,g,h)
  y = choice(U32.shrn(a,2n),U32.shrn(b,2n),U32.shrn(c,2n),U32.shrn(d,2n),U32.shrn(e,2n),U32.shrn(f,2n),U32.shrn(g,2n),U32.shrn(h,2n))
  +v = U32.mul(286331153,U32.or(x,U32.shln(y,2n)))
  packed(fill(a,v),fill(b,v),fill(c,v),fill(d,v),fill(e,v),fill(f,v),fill(g,v),fill(h,v))

def compress(on: Bool, t: B.Page) -> B.Page:
  match on t:
    case True{} B.Octet{B.WordOf{a},B.WordOf{b},B.WordOf{c},B.WordOf{d},B.WordOf{e},B.WordOf{f},B.WordOf{g},B.WordOf{h}}:
      choose(a,b,c,d,e,f,g,h)
    case _ _: t

# Hash-cons the repeated rank patterns within a plane. The table is
# scratch space. An exact comparison before reuse handles collisions.
def mix(a: U32, b: U32, c: U32, d: U32) -> U32:
  U32.xor(U32.add(U32.mul(2654435761,a),U32.mul(2246822519,b)),
    U32.add(U32.mul(3266489917,c),U32.mul(668265263,d)))

def hash(t: B.Page) -> U32:
  match t:
    case B.Rank{a,b,c,d,e,f,g,h}: U32.xor(mix(a,b,c,d),mix(e,f,g,h))
    case B.White{a,b,c,d}: mix(a,b,c,d)
    case B.Black{a,b,c,d}: mix(a,b,c,d)
    case B.BlackWinOrDraw{a,b}: mix(a,b,2,0)
    case B.WhiteToMove{a,b}: mix(a,b,3,0)
    case B.BlackToMove{a,b}: mix(a,b,4,0)
    case B.WhiteMove{a,b}: mix(a,b,0,0)
    case B.WhiteForces{a,b}: mix(a,b,1,0)
    case B.BlackForces{a,b,c,d}: mix(a,b,c,d)
    case B.FirstMove{a,b,c,d}: mix(a,b,c,d)
    case B.Octet{B.WordOf{a},B.WordOf{b},B.WordOf{c},B.WordOf{d},B.WordOf{e},B.WordOf{f},B.WordOf{g},B.WordOf{h}}:
      U32.add(mix(a,b,c,d),U32.mul(374761393,mix(e,f,g,h)))
    case _: 0

def four(a: U32, b: U32, c: U32, d: U32, e: U32, f: U32, g: U32, h: U32) -> Bool:
  U32.is_eq(a,e) && U32.is_eq(b,f) && U32.is_eq(c,g) && U32.is_eq(d,h)

def equal(x: B.Page, y: B.Page) -> Bool:
  match x y:
    case B.Rank{a,b,c,d,e,f,g,h} B.Rank{i,j,k,l,m,n,o,p}: four(a,b,c,d,i,j,k,l) && four(e,f,g,h,m,n,o,p)
    case B.White{a,b,c,d} B.White{e,f,g,h}: four(a,b,c,d,e,f,g,h)
    case B.Black{a,b,c,d} B.Black{e,f,g,h}: four(a,b,c,d,e,f,g,h)
    case B.BlackWinOrDraw{a,b} B.BlackWinOrDraw{c,d}: U32.is_eq(a,c) && U32.is_eq(b,d)
    case B.WhiteToMove{a,b} B.WhiteToMove{c,d}: U32.is_eq(a,c) && U32.is_eq(b,d)
    case B.BlackToMove{a,b} B.BlackToMove{c,d}: U32.is_eq(a,c) && U32.is_eq(b,d)
    case B.WhiteMove{a,b} B.WhiteMove{c,d}: U32.is_eq(a,c) && U32.is_eq(b,d)
    case B.WhiteForces{a,b} B.WhiteForces{c,d}: U32.is_eq(a,c) && U32.is_eq(b,d)
    case B.BlackForces{a,b,c,d} B.BlackForces{e,f,g,h}: four(a,b,c,d,e,f,g,h)
    case B.FirstMove{a,b,c,d} B.FirstMove{e,f,g,h}: four(a,b,c,d,e,f,g,h)
    case B.Octet{B.WordOf{a},B.WordOf{b},B.WordOf{c},B.WordOf{d},B.WordOf{e},B.WordOf{f},B.WordOf{g},B.WordOf{h}} B.Octet{i,j,k,l,m,n,o,p}:
      B.same(a,i) && B.same(b,j) && B.same(c,k) && B.same(d,l) && B.same(e,m) && B.same(f,n) && B.same(g,o) && B.same(h,p)
    case _ _: False{}

type State is Type:
  State{labels: Array<U32>, cache: Array<B.Page>, parts: B.Partial}

def retain(hit: Bool, i: U32, t: B.Page, +p: B.Page, a: Array<U32>, cache: Array<B.Page>, parts: B.Partial) -> State:
  match hit:
    case True{}: State{a,cache,B.Next{t,parts}}
    case False{}: State{a,Array.set(B.Page,cache,i,p),B.Next{p,parts}}

def reuse(i: U32, +p: B.Page, a: Array<U32>, parts: B.Partial, r: Array<B.Page> & B.Page) -> State:
  (cache,+t) = r
  retain(equal(p,t),i,t,p,a,cache,parts)

def save(+p: B.Page, a: Array<U32>, cache: Array<B.Page>, parts: B.Partial) -> State:
  match p:
    case B.WordOf{_}: State{a,cache,B.Next{p,parts}}
    case _:
      +i = U32.shrn(hash(p),20n)
      reuse(i,p,a,parts,Array.get(B.Page,cache,i))

def block(on: Bool, cache: Array<B.Page>, parts: B.Partial, r: Array<U32> & B.Page) -> State:
  (a,t) = r
  save(compress(on,t),a,cache,parts)

# Each uniform child stores the two scores repeated sixteen times
# per side. Eight such children take one immediate word.
def plain(+x: U32) -> Bool: U32.is_eq(x,U32.mul(286331153,U32.and(x,15)))

def digits(a: U32, b: U32, c: U32, d: U32) -> U32:
  U32.or(U32.or(U32.and(a,15),U32.and(b,240)),U32.or(U32.and(c,3840),U32.and(d,61440)))

def small(on: Bool, x: U32, t: B.Page) -> B.Page:
  match on:
    case True{}: B.Constants{x}
    case False{}: t

def collapse(+t: B.Page) -> B.Page:
  match t:
    case B.Octet{B.WordOf{+a},B.WordOf{+b},B.WordOf{+c},B.WordOf{+d},B.WordOf{+e},B.WordOf{+f},B.WordOf{+g},B.WordOf{+h}}:
      yes = plain(a) && plain(b) && plain(c) && plain(d) && plain(e) && plain(f) && plain(g) && plain(h)
      small(yes,U32.or(digits(a,b,c,d),U32.shln(digits(e,f,g,h),16n)),t)
    case _: t

def merge(parts: B.Partial, state: State) -> State:
  State{a,cache,xs} = state
  State{a,cache,B.Next{collapse(B.finish(xs)),parts}}

def grow(n: Nat, +s: W.Layout, +base: U32, state: State) -> State:
  match n state:
    case 0n State{a,cache,xs}: block(Mask.regular(s,base),cache,xs,B.next(B.grow(1n,base,(a,B.Start{}))))
    case 1n++j State{a,cache,xs}:
      +k = U32.shln(base,3n)
      t0 = grow(j,s,k,State{a,cache,B.Start{}})
      t1 = grow(j,s,U32.or(k,1),t0)
      t2 = grow(j,s,U32.or(k,2),t1)
      t3 = grow(j,s,U32.or(k,3),t2)
      t4 = grow(j,s,U32.or(k,4),t3)
      t5 = grow(j,s,U32.or(k,5),t4)
      t6 = grow(j,s,U32.or(k,6),t5)
      t7 = grow(j,s,U32.or(k,7),t6)
      merge(xs,t7)

def finish(s: W.Layout, r: State) -> Array<U32> & B.Page:
  State{a,_,xs} = r
  (a,B.Guarded{s,B.finish(xs)})

def build(size: B.Size, +s: W.Layout, a: Array<U32>) -> Array<U32> & B.Page:
  finish(s,grow(Nat.sub(B.levels(size),1n),s,0,State{a,Array.new(B.Page,12n,B.WordOf{0}),B.Start{}}))
