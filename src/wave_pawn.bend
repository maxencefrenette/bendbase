import Base
import ../laws/move_rules.bend as Chess
import ./pawn_cache.bend as B
import ./pawn_index.bend as I
import ./table_layout.bend as Plane
import ./table_address.bend as Key
import ./three_man_layers.bend as Single
import ./four_man_material.bend as M
import ./four_man_index.bend as Index
import ./four_man_table.bend as Four
import ./wdl_trie.bend as T
import ./wave_map.bend as Path
import ./wave_geometry.bend as G
import ./wave_index.bend as W
import ./wave_seed.bend as S
import ./wave_pair.bend as Pair
import ./wave_page.bend as Page
import ./wave_view.bend as V
import ./wave_rights.bend as Rights
import ./move_targets.bend as Moves
import ./pawn_layers.bend as Layers
import ./wave_solve.bend as Solve

# Every pawn push, capture or promotion goes to a table that is
# already complete. Rate it from the side making the zeroing move.
def pawn(w: Bool) -> U32: G.choose(w,5,6)

def layout(s: I.Layout) -> W.Layout:
  match s:
    case I.Solo{+w,x}: W.Layout{pawn(w),7,w,w,x,64,1n}
    case I.WithPiece{+w,y,v,t}: W.Layout{M.number(t),pawn(w),v,w,64,y,7n}
    case I.WithPawn{+w,x,+v,y}: W.Layout{pawn(w),pawn(v),w,v,x,y,1n}

def kind(t: U32) -> Chess.KindOfMan:
  match t:
    case 1: Chess.Knight{}
    case 2: Chess.Bishop{}
    case 3: Chess.Rook{}
    case 4: Chess.Queen{}
    case _: Chess.Pawn{}

# The proposal only asks about legal successors. Padding may hold
# arbitrary scores here. The independent move check uses masked reads.
def read(t: T.Table, k: Key.Key) -> U32:
  match t:
    case T.Slab{_,_,_,+s,Page.Guarded{_,m}}: Pair.result(Page.read(Path.size(s),m,Path.location(s,Key.low(k))))
    case T.Slab{_,_,_,s,m}: Pair.result(Path.score(s,m,Key.low(k)))
    case x: Pair.result(T.read(x,k))

def fixed(s: Plane.Layout, t: T.Table, k: U32) -> U32:
  match s:
    case Plane.Layout{c,Plane.FixedPawns{l}}: read(t,Plane.fixed_key(c,l,k,0))
    case _: 2

def mobile(turn: Bool, a: U32, b: U32, x: U32) -> U32:
  U32.or(U32.or(G.choose(turn,1,0),U32.shl(a)),U32.or(U32.shln(b,7n),U32.shln(x,13n)))

def side(t: Four.Tables, owner: Bool, k: U32) -> U32:
  match t owner:
    case Four.WhiteFirst{page} _: read(page,Key.small(k))
    case Four.Shared{page} _: read(page,Key.small(k))
    case Four.Both{page,_} True{}: read(page,Key.small(k))
    case Four.Both{_,page} False{}: read(page,Key.small(k))

def pair(swap: Bool, +n: Nat, +p: M.Pairing, t: Four.Tables, w: Bool, a: U32, b: U32, x: U32, +u: Bool, y: U32, +v: Bool) -> U32:
  match swap:
    case False{}: side(t,u,Index.index(n,p,u,U32.or(mobile(w,a,b,x),U32.shln(y,19n))))
    case True{}: side(t,v,Index.index(n,p,v,U32.or(mobile(w,a,b,y),U32.shln(x,19n))))

def before(+pairing: M.Pairing, +x: U32, u: Bool, tx: U32, +y: U32, ty: U32) -> Bool:
  +a = M.piece_id(M.officer(kind(tx)))
  +b = M.piece_id(M.officer(kind(ty)))
  U32.is_lt(b,a) || (U32.is_eq(a,b) && Bool.pick(Bool,Index.equal_split(pairing),Bool.not(u),U32.is_lt(y,x)))

def entry(e: B.Entry, w: Bool, a: U32, b: U32, +x: U32, +u: Bool, +tx: U32, +y: U32, v: Bool, +ty: U32) -> U32:
  match e:
    case B.Single{t}: Pair.captured(Single.find(t,Pair.single(tx,a,b,x,u,w)))
    case B.Slice{_,s,_,t}: fixed(s,t,mobile(w,a,b,G.choose(U32.is_lt(tx,5),x,G.choose(U32.is_lt(ty,5),y,0))))
    case B.ReflectedSlice{_,s,_,t}: fixed(s,t,mobile(w,a,b,G.choose(U32.is_lt(tx,5),x,G.choose(U32.is_lt(ty,5),y,0))))
    case B.Pair{n,+p,t}: pair(before(p,x,u,tx,y,ty),n,p,t,w,a,b,x,u,y,v)

# Keep the table borrowed for the entire probe. Returning a table
# from a directory lookup would share its storage on every push.
type Query is Data:
  Query{turn: Bool, a: U32, b: U32, x: U32, u: Bool, tx: U32, y: U32, v: Bool, ty: U32}

def take(q: Query, e: B.Entry) -> U32:
  match q:
    case Query{w,a,b,x,u,tx,y,v,ty}: entry(e,w,a,b,x,u,tx,y,v,ty)

def seek(b: B.Book, +k: Key.Key, bit: Bool, q: Query) -> U32:
  match b bit:
    case B.Empty{} _: 0
    case B.Leaf{e} _: take(q,e)
    case B.Branch{l,_} False{}:
      +next = Key.half(k)
      seek(l,next,Key.odd(next),q)
    case B.Branch{_,r} True{}:
      +next = Key.half(k)
      seek(r,next,Key.odd(next),q)

def lower(v: U32, b: B.Book, +k: Key.Key, q: Query) -> U32:
  match v:
    case 0:
      +out = seek(b,k,Key.odd(k),q)
      G.choose(U32.is_zero(out),2,out)
    case _: v

def search(c: B.Stock, +k: Key.Key, hit: Bool, +q: Query) -> U32:
  match c hit:
    case B.Cached{_,e,_} True{}: take(q,e)
    case B.Cached{_,_,+rest} False{}: search(rest,k,B.matches(rest,k),q)
    case B.Stock{l,b} _: lower(seek(b,k,Key.odd(k),q),l,k,q)

def men(x: U32, u: Bool, tx: U32, y: U32, v: Bool, ty: U32) -> I.Men:
  match ty:
    case 7: I.One{u,x,kind(tx)}
    case other: I.Two{u,x,kind(tx),v,y,kind(other)}

def score(+c: B.Stock, w: Bool, a: U32, b: U32, +x: U32, +u: Bool, +tx: U32, +y: U32, +v: Bool, +ty: U32, ep: U32) -> U32:
  +k = B.ordinary_key(men(x,u,tx,y,v,ty),ep)
  search(c,k,B.matches(c,k),Query{w,a,b,x,u,tx,y,v,ty})

# A winning reset settles this position. Only probe the next
# promotion if it can still improve on the previous choices.
def minor(best: U32, +c: B.Stock, +w: Bool, +a: U32, +b: U32, +x: U32, +u: Bool, +y: U32, +v: Bool, +ty: U32) -> U32:
  match best:
    case 3: 3
    case value: U32.max(value,U32.max(score(c,w,a,b,x,u,2,y,v,ty,64),score(c,w,a,b,x,u,1,y,v,ty,64)))

def major(queen: U32, +c: B.Stock, +w: Bool, +a: U32, +b: U32, +x: U32, +u: Bool, +y: U32, +v: Bool, +ty: U32) -> U32:
  match queen:
    case 3: 3
    case value: minor(U32.max(value,score(c,w,a,b,x,u,3,y,v,ty,64)),c,w,a,b,x,u,y,v,ty)

def promote(last: Bool, +c: B.Stock, +w: Bool, +a: U32, +b: U32, +x: U32, +u: Bool, tx: U32, +y: U32, +v: Bool, +ty: U32, ep: U32) -> U32:
  match last:
    case False{}: score(c,w,a,b,x,u,tx,y,v,ty,ep)
    case True{}: major(score(c,w,a,b,x,u,4,y,v,ty,64),c,w,a,b,x,u,y,v,ty)

def move(c: B.Stock, w: Bool, a: U32, b: U32, +x: U32, +u: Bool, +tx: U32, y: U32, v: Bool, ty: U32, double: Bool) -> U32:
  +last = S.pawn_kind(tx) && U32.is_eq(G.rank(x),G.choose(u,7,0))
  +ep = G.choose(double,G.choose(u,U32.sub(x,8),U32.add(x,8)),64)
  promote(last,c,w,a,b,x,u,tx,y,v,ty,ep)

type Stock is Data:
  Stock{tables: B.Stock, layout: W.Layout}

# For a white pawn with an officer the forward move keeps the
# entire mobile address. The one-step and two-step tables come
# first in the stock, ahead of any captures.
def after_push(e: B.Entry, a: U32, b: U32, x: U32, y: U32) -> U32:
  match e:
    case B.Slice{_,_,_,T.Slab{_,_,_,_,Page.Guarded{W.Layout{_,_,_,True{},_,s,7n},m}}}:
      G.choose(U32.is_eq(s,y),Pair.result(Page.read(Page.Mobile{},m,W.address(7n,a,b,x,64,0))),0)
    case _: 0

def next(c: B.Stock, a: U32, b: U32, x: U32, y: U32, double: Bool) -> U32:
  match c double:
    case B.Cached{_,e,_} False{}: after_push(e,a,b,x,y)
    case B.Cached{_,_,B.Cached{_,e,_}} True{}: after_push(e,a,b,x,y)
    case _ _: 0

def advance(result: U32, c: B.Stock, a: U32, b: U32, x: U32, u: Bool, tx: U32, y: U32, d: Bool) -> U32:
  match result:
    case 0: move(c,False{},a,b,y,True{},5,x,u,tx,d)
    case n: n

def evaluate(r: S.Reset, stock: Stock) -> U32:
  match r stock:
    case S.Capture{7,_,_,_,_,_} _: 2
    case S.Capture{t,a,b,x,u,w} Stock{c,_}: move(c,w,a,b,x,u,t,64,False{},7,False{})
    case S.Advance{True{},a,b,x,y,d} Stock{c,W.Layout{tx,ty,+u,v,_,_,_}}: move(c,Bool.not(u),a,b,x,u,tx,y,v,ty,d)
    case S.Advance{False{},+a,+b,+x,+y,+d} Stock{+c,W.Layout{tx,5,u,True{},_,_,7n}}:
      advance(next(c,a,b,x,y,d),c,a,b,x,u,tx,y,d)
    case S.Advance{False{},a,b,x,y,d} Stock{c,W.Layout{tx,ty,u,+v,_,_,_}}: move(c,Bool.not(v),a,b,y,v,ty,x,u,tx,d)

def reset(stock: Stock, r: S.Reset) -> U32: evaluate(r,stock)

# The directory addresses colors and files in their common orientation.
def canonical(+s: I.Layout) -> I.Layout:
  +v = Bool.pick(I.Layout,I.mirrored(s),I.reflected(s),s)
  Bool.pick(I.Layout,I.wing(v),I.across(v),v)

def ordinary(s: I.Layout, c: B.Stock) -> Array<U32>:
  +l = layout(canonical(s))
  Solve.generate(~Stock,~reset,Stock{c,l},l)


def size(s: I.Layout) -> Page.Size:
  match s:
    case I.WithPiece{_,_,_,_}: Page.Mobile{}
    case _: Page.Kings{}

def scheme(castle: Bool, across: Bool, s: Page.Size) -> Path.Scheme:
  match castle:
    case False{}: Path.Pawns{s}
    case True{}: Path.RookPawn{across}

def frame(castle: Bool, across: Bool, n: Nat, s: Page.Size) -> V.Layout:
  V.Layout{n,scheme(castle,across,s)}

type Job is Data:
  Job{storage: V.Layout, moves: Moves.Table, plane: Plane.Layout, cache: B.Stock}

def leaf(job: Job, +k: U32, a: Array<U32>) -> Rights.State:
  match job:
    case Job{+w,book,s,c}:
      Rights.node(w,Path.location(V.scheme(w),k),Layers.entry(True{}, book,V.width(w),s,64,c,Key.small(k)),a)

def rights(n: Nat, +job: Job, r: Rights.State) -> Rights.State:
  match n:
    case 0n: r
    case 1n++j:
      (a,prev) = r
      +i = U32.from_nat(j)
      +tag = U32.shln(1,U32.to_nat(U32.shrn(i,7n)))
      k = U32.or(U32.mul(130,tag),U32.or(U32.and(i,1),U32.shln(U32.and(i,126),12n)))
      rights(j,job,Rights.merge(prev,leaf(job,k,a)))

def patch(across: Bool, s: I.Layout, c: B.Stock, book: Moves.Table, a: Array<U32>) -> Array<U32>:
  w = frame(True{},across,19n,Page.Mobile{})
  l = {Plane.Layout{True{},Plane.FixedPawns{s}} : Plane.Layout}
  Rights.finish(rights(512n,Job{w,book,l,c},(a,Rights.Empty{})))

def fill(on: Bool, +s: I.Layout, +c: B.Stock, +book: Moves.Table, a: Array<U32>) -> Array<U32>:
  match on:
    case False{}: a
    case True{}: patch(True{},I.across(s),c,book,patch(False{},s,c,book,a))

def labels(on: Bool, +s: I.Layout, +c: B.Stock, book: Moves.Table) -> Array<U32>:
  fill(on,s,c,book,ordinary(s,c))
