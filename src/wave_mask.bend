import Base
import ./wave_geometry.bend as G
import ./wave_index.bend as W

# A word represents both turns for a rank of eight possible destinations
# of the last mobile officer. Reconstruct the holes (overlapping men and
# an unsafe previous mover) so the stored word can repeat across holes.
# The seal checks the final word, including this reconstruction.
def spread(+bits: U32) -> U32:
  +a = U32.and(U32.or(bits,U32.shln(bits,12n)),983055)
  +b = U32.and(U32.or(a,U32.shln(a,6n)),50529027)
  U32.and(U32.or(b,U32.shln(b,3n)),286331153)

def flag(+s: U32, r: U32) -> U32:
  G.choose(U32.is_eq(G.rank(s),r),G.bit(G.file(s)),0)

def between(+lo: U32, hi: U32) -> U32:
  U32.and(U32.sub(G.bit(hi),1),U32.not(U32.sub(G.bit(U32.inc(lo)),1)))

def line(+r: U32, +a: U32, +b: U32) -> U32:
  +p = G.rank(a)
  +q = G.rank(b)
  +x = G.file(a)
  +y = G.file(b)
  +delta = G.delta(r,p)
  +col = G.choose(U32.is_eq(x,y),x,G.choose(U32.is_lt(x,y),U32.add(x,delta),U32.sub(x,delta)))
  +inside = U32.is_gt(r,U32.min(p,q)) && U32.is_lt(r,U32.max(p,q))
  +flat = U32.is_eq(p,q) && U32.is_eq(r,p)
  G.choose(flat,between(U32.min(x,y),U32.max(x,y)),G.choose(inside,G.bit(col),0))

def slide(+t: U32, +x: U32, +y: U32) -> Bool:
  (U32.is_ne(t,3) && U32.is_eq(x,y)) || (U32.is_ne(t,2) && (U32.is_zero(x) || U32.is_zero(y)))

def ray(on: Bool, +a: U32, +k: U32, +blocker: U32, r: U32) -> U32:
  match on:
    case False{}: 0
    case True{}:
      +screens = line(G.rank(blocker),a,k)
      +open = U32.is_zero(U32.and(screens,G.bit(G.file(blocker))))
      G.choose(open,U32.and(255,U32.not(line(r,a,k))),0)

# For a pawn plane the fixed man is a pawn. A sliding attack needs a
# blocker check only when the fixed man is aligned with the king.
def fixed(+t: U32, +a: U32, +k: U32, blocker: U32, r: U32) -> U32:
  match t:
    case 5: G.choose(U32.is_eq(G.delta(G.file(a),G.file(k)),1) && U32.is_eq(G.rank(k),U32.inc(G.rank(a))),255,0)
    case 6: G.choose(U32.is_eq(G.delta(G.file(a),G.file(k)),1) && U32.is_eq(G.rank(a),U32.inc(G.rank(k))),255,0)
    case 1: G.choose(U32.is_eq(U32.mul(G.delta(G.file(a),G.file(k)),G.delta(G.rank(a),G.rank(k))),2),255,0)
    case _: ray(slide(t,G.delta(G.file(a),G.file(k)),G.delta(G.rank(a),G.rank(k))),a,k,blocker,r)

# Beyond a blocker on a ray the mobile officer cannot give check.
def shadow(+k: U32, +s: U32, +r: U32) -> U32:
  +p = G.rank(k)
  +q = G.rank(s)
  +x = G.file(k)
  +y = G.file(s)
  +d = G.delta(r,p)
  +left = U32.is_lt(y,x)
  +same = Bool.not(Bool.xor(U32.is_lt(q,p),U32.is_lt(r,p)))
  +across = G.choose(left,U32.sub(G.bit(y),1),U32.shln(255,U32.to_nat(y)))
  +on = same && U32.is_lt(G.delta(q,p),d)
  +diag = G.choose(U32.is_eq(G.delta(x,y),G.delta(p,q)),G.bit(G.choose(left,U32.sub(x,d),U32.add(x,d))),0)
  G.choose(U32.is_eq(p,q),G.choose(U32.is_eq(r,p),across,0),G.choose(on,G.choose(U32.is_eq(x,y),G.bit(x),diag),0))

def wings(+f: U32, +d: U32) -> U32:
  U32.or(G.bit(U32.sub(f,d)),G.bit(U32.add(f,d)))

def attacks(+t: U32, +k: U32, a: U32, b: U32, +r: U32, +d: U32, +f: U32) -> U32:
  match t:
    case 1:
      +knight = G.choose(U32.is_ge(d,1) && U32.is_le(d,2),wings(f,U32.sub(3,d)),0)
      U32.and(255,knight)
    case _:
      +rook = G.choose(U32.is_zero(d),255,G.bit(f))
      +bishop = wings(f,d)
      +both = U32.or(G.choose(U32.is_ne(t,2),rook,0),G.choose(U32.is_ne(t,3),bishop,0))
      +shield = U32.or(shadow(k,a,r),shadow(k,b,r))
      U32.and(255,U32.and(both,U32.not(shield)))

def mobile(+t: U32, +k: U32, a: U32, b: U32, +r: U32) -> U32:
  attacks(t,k,a,b,r,G.delta(G.rank(k),r),G.file(k))

def slots(+a: U32, +b: U32, +x: U32, tx: U32, +u: Bool, ty: U32, +v: Bool, +r: U32) -> U32:
  +apart = G.far(a,b) && U32.is_ne(a,x) && U32.is_ne(b,x)
  +used = U32.or(flag(a,r),U32.or(flag(b,r),flag(x,r)))
  +p = fixed(tx,x,G.choose(u,b,a),G.choose(u,a,b),r)
  +q = mobile(ty,G.choose(v,b,a),G.choose(v,a,b),x,r)
  +white = U32.or(used,U32.or(G.choose(u,p,0),G.choose(v,q,0)))
  +black = U32.or(used,U32.or(G.choose(u,0,p),G.choose(v,0,q)))
  G.choose(apart,U32.or(U32.mul(12,spread(white)),U32.mul(3,spread(black))),4294967295)

# Inverse of the ten white-king runs in W.group. The four diagonal
# runs store only the lower triangle. Each run omits touching kings.
def threshold(i: U32, n: U32, v: U32) -> U32: G.choose(U32.is_ge(i,n),v,0)

def triangle(+i: U32) -> U32:
  +r = G.choose(U32.is_lt(i,10),
    G.choose(U32.is_lt(i,3),G.choose(U32.is_zero(i),0,1),G.choose(U32.is_lt(i,6),2,3)),
    G.choose(U32.is_lt(i,21),G.choose(U32.is_lt(i,15),4,5),G.choose(U32.is_lt(i,28),6,7)))
  U32.add(i,U32.sub(U32.shln(r,3n),U32.shr(U32.mul(r,U32.inc(r)))))

def diagonal(+r: U32, +i: U32) -> U32:
  +s = U32.sub(r,1)
  +a = U32.sub(U32.shr(U32.mul(r,U32.inc(r))),1)
  +b = U32.add(a,s)
  +skipped = U32.add(threshold(i,a,1),U32.add(threshold(i,b,2),threshold(i,U32.add(b,s),3)))
  triangle(U32.add(i,G.choose(U32.is_zero(r),3,skipped)))

def column(+a: U32, +i: U32) -> U32:
  +f = G.file(a)
  +count = G.choose(U32.is_zero(f),2,3)
  +first = U32.sub(a,U32.sub(10,G.choose(U32.is_zero(f),2,1)))
  +stride = U32.sub(8,count)
  +second = U32.add(first,stride)
  +k = U32.add(threshold(i,first,count),U32.add(threshold(i,second,count),threshold(i,U32.add(second,stride),count)))
  U32.add(i,k)

def start(+g: U32) -> U32:
  G.choose(U32.is_lt(g,234),
    G.choose(U32.is_lt(g,91),G.choose(U32.is_lt(g,33),0,8),
      G.choose(U32.is_lt(g,121),9,G.choose(U32.is_lt(g,179),16,17))),
    G.choose(U32.is_lt(g,322),G.choose(U32.is_lt(g,264),18,24),
      G.choose(U32.is_lt(g,377),25,G.choose(U32.is_lt(g,432),26,27))))

def base(a: U32) -> U32:
  match a:
    case 0: 0
    case 8: 33
    case 9: 91
    case 16: 121
    case 17: 179
    case 18: 234
    case 24: 264
    case 25: 322
    case 26: 377
    case _: 432

def end(+a: U32, +i: U32) -> U32:
  +r = G.rank(a)
  G.choose(U32.is_eq(r,G.file(a)),diagonal(r,i),column(a,i))

def pair(active: Bool, +g: U32, x: U32, tx: U32, u: Bool, ty: U32, v: Bool, r: U32) -> U32:
  match active:
    case False{}: 0
    case True{}:
      +a = start(g)
      slots(a,end(a,U32.sub(g,base(a))),x,tx,u,ty,v,r)

def plane(active: Bool, a: U32, b: U32, y: U32, ty: U32, v: Bool, tx: U32, u: Bool, r: U32) -> U32:
  match active:
    case False{}: 0
    case True{}: slots(a,b,y,ty,v,tx,u,r)

# With no mobile officer the last eight squares are one rank of
# black-king destinations. Reject occupied squares and both kinds
# of illegal checks, with the same turn bits as the larger layouts.
def sides(+x: U32) -> U32: U32.and(255,U32.or(U32.shl(x),U32.shr(x)))

def checks(+t: U32, +p: U32, +a: U32, r: U32) -> U32:
  match t:
    case 5: flag(p,U32.sub(r,1))
    case 6: G.choose(U32.is_eq(G.rank(p),U32.inc(G.rank(a))) && U32.is_eq(G.delta(G.file(p),G.file(a)),1),255,0)
    case _: 0

def kings(+a: U32, +r: U32, +x: U32, +tx: U32, +y: U32, +ty: U32) -> U32:
  +legal = U32.is_ne(a,x) && U32.is_ne(a,y) && U32.is_ne(x,y)
  +near = G.choose(U32.is_le(G.delta(G.rank(a),r),1),G.bit(G.file(a)),0)
  +used = U32.or(U32.or(near,sides(near)),U32.or(flag(x,r),flag(y,r)))
  +p = checks(tx,x,a,r)
  +q = checks(ty,y,a,r)
  +white = sides(U32.or(G.choose(U32.is_eq(tx,5),p,0),G.choose(U32.is_eq(ty,5),q,0)))
  +black = U32.or(G.choose(U32.is_eq(tx,6),p,0),G.choose(U32.is_eq(ty,6),q,0))
  G.choose(legal,U32.or(U32.mul(12,spread(U32.or(used,white))),U32.mul(3,spread(U32.or(used,black)))),4294967295)

def mask(s: W.Layout, +k: U32) -> U32:
  match s:
    case W.Layout{tx,ty,_,_,x,y,1n}: kings(U32.shrn(k,3n),U32.and(k,7),x,tx,y,ty)
    case W.Layout{tx,ty,u,v,_,_,13n}:
      +g = U32.shrn(k,9n)
      pair(U32.is_lt(g,462),g,U32.and(U32.shrn(k,3n),63),tx,u,ty,v,U32.and(k,7))
    case W.Layout{tx,ty,u,v,_,y,7n}:
      +a = U32.shrn(k,9n)
      +b = U32.and(U32.shrn(k,3n),63)
      plane(U32.is_ne(a,b),a,b,y,ty,v,tx,u,U32.and(k,7))
    case _: 0

def regular(s: W.Layout, +i: U32) -> Bool:
  match s:
    case W.Layout{_,_,_,_,_,_,1n}: True{}
    case W.Layout{_,_,_,_,_,_,13n}: U32.is_lt(U32.shrn(i,6n),462)
    case W.Layout{_,_,_,_,_,_,7n}: U32.is_ne(U32.shrn(i,6n),U32.and(i,63))
    case _: False{}
