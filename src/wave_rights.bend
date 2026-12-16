import Base
import ./four_man_material.bend as M
import ./four_man_graph.bend as D
import ./four_man_layers.bend as G
import ./four_man_sparse_edges.bend as E
import ./wave_page.bend as B
import ./wave_pair.bend as Pair
import ./wave_single.bend as One
import ./wave_solve.bend as Solve
import ./wave_view.bend as V
import ./wave_map.bend as Path
import ./capture_tables.bend as Lower
import ./clock_profile.bend as P
import ./table_address.bend as Key
import ./move_targets.bend as Moves

# Retaining a castling right pins a king and a rook in place. Solve
# this small subgraph after the ordinary positions. Only keep links
# which stay inside it, folding every exit into the initial score.
type Block is Data:
  Empty{}
  Rule{slot: U32, base: P.Profile, links: List<&2,U32>}
  Join{a: Block, b: Block}

def join(l: Block, r: Block) -> Block:
  match l r:
    case Empty{} _: r
    case _ Empty{}: l
    case _ _: Join{l,r}

def State() -> Type: Array<U32> & Block

def init(k: U32, p: P.Profile, a: Array<U32>) -> State: (a,Rule{k,p,[]})

def exit(k: U32, xs: List<&2,U32>, r: V.State) -> State:
  (a,p) = r
  (a,Rule{k,p,xs})

def insert(k: U32, p: P.Profile, xs: List<&2,U32>, j: U32, a: Array<U32>) -> State:
  (a,Rule{k,p,j <> xs})

def slot(s: Path.Scheme, i: U32) -> U32:
  match s:
    case Path.Officers{_,_}: Path.reserved(i)
    case _: Path.location(s,i)

def linked(w: V.Layout, j: U32, keep: Bool, k: U32, p: P.Profile, xs: List<&2,U32>, a: Array<U32>) -> State:
  match keep:
    case False{}: exit(k,xs,V.push(~V.read,w,j,a,p))
    case True{}: insert(k,p,xs,slot(V.scheme(w),j),a)

def step(w: V.Layout, +j: U32, keep: Bool, a: Array<U32>, q: Block) -> State:
  match q:
    case Rule{k,p,xs}: linked(w,j,keep,k,p,xs,a)
    case _: (a,q)

def add(w: V.Layout, +j: U32, +keep: Bool, r: State) -> State:
  (a,q) = r
  step(w,j,keep,a,q)

def read(w: V.Layout, +j: U32, r: State) -> State:
  +tag = U32.and(U32.shr(j),63)
  +same = U32.is_eq(tag,U32.and(U32.shrn(j,7n),63))
  add(w,j,same,r)

def fixed(v: P.Profile, a: Array<U32>, q: Block) -> State:
  match q:
    case Rule{k,p,xs}: (a,Rule{k,P.better(p,v),xs})
    case _: (a,q)

def fold(+w: V.Layout, xs: D.Edges, r: State) -> State:
  match xs:
    case D.End{}: r
    case D.Fixed{v,t}:
      (a,q) = r
      fold(w,t,fixed(P.reset(v),a,q))
    case D.Indexed{x,t}: fold(w,t,read(w,x,r))
    case D.TwoKeys{x,y,t}: fold(w,t,read(w,y,read(w,x,r)))
    case D.ThreeKeys{x,y,z,t}: fold(w,t,read(w,z,read(w,y,read(w,x,r))))
    case D.FourKeys{x,y,z,i,t}: fold(w,t,read(w,i,read(w,z,read(w,y,read(w,x,r)))))
    case _: r

def node(w: V.Layout, k: U32, g: G.Graph, a: Array<U32>) -> State:
  match g:
    case G.Vertex{True{},_,xs}: fold(w,xs,init(k,P.LossIn{0n},a))
    case G.Vertex{False{},True{},_}: init(k,P.LossIn{0n},a)
    case G.Vertex{False{},False{},_}: init(k,P.Drawn{},a)
    case _: (a,Empty{})

def merge(prev: Block, q: State) -> State:
  (a,t) = q
  (a,join(prev,t))

type Job is Data:
  Job{frame: V.Layout, s: D.Layout, book: Moves.Table, c: Lower.Cache}

def leaf(job: Job, +i: U32, a: Array<U32>) -> State:
  match job:
    case Job{w,+s,book,c}:
      +k = Key.small(i)
      node(w,Path.reserved(i),G.read(True{},book,s,c,k,E.enabled(s,k)),a)

def build(n: Nat, +stride: U32, +k: U32, +job: Job, r: State) -> State:
  match n:
    case 0n:
      (a,prev) = r
      merge(prev,leaf(job,k,a))
    case 1n++d:
      (a,prev) = r
      +next = U32.shl(stride)
      left = build(d,next,k,job,(a,Empty{}))
      merge(prev,build(d,next,U32.or(k,stride),job,left))

def tags(n: Nat, +job: Job, r: State) -> State:
  match n:
    case 0n: r
    case 1n++d:
      +tag = U32.add(2,U32.shr(U32.from_nat(d)))
      +k = U32.or(U32.and(U32.from_nat(d),1),U32.mul(tag,130))
      tags(d,job,build(12n,8192,k,job,r))

def best(xs: List<&2,U32>, r: V.State) -> V.State:
  match xs:
    case Nil{}: r
    case j <> tail:
      (a,p) = r
      best(tail,V.advance(B.lookup(B.Pair{},j,a),p))

def Change() -> Type: Array<U32> & Bool

def write(+k: U32, +v: U32, changed: Bool, r: Array<U32> & U32) -> Change:
  (a,+old) = r
  +mask = U32.shln(255,Solve.shift(k))
  +updated = U32.or(U32.and(old,U32.not(mask)),U32.shln(v,Solve.shift(k)))
  a[U32.shrn(k,2n)] <- updated
  (a,changed || U32.is_ne(old,updated))

def update(+k: U32, changed: Bool, r: V.State) -> Change:
  (a,p) = r
  write(k,One.encode(p),changed,a[U32.shrn(k,2n)])

def visit(t: Block, r: Change) -> Change:
  match t:
    case Empty{}: r
    case Rule{k,p,xs}:
      (a,changed) = r
      update(k,changed,best(xs,(a,p)))
    case Join{x,y}: visit(y,visit(x,r))

def visit_if(on: Bool, t: Block, a: Array<U32>) -> Change:
  match on:
    case False{}: (a,False{})
    case True{}: visit(t,(a,False{}))

def solve(n: Nat, +t: Block, r: Change) -> Array<U32>:
  match n:
    case 0n:
      (a,_) = r
      a
    case 1n++d:
      (a,on) = r
      solve(d,t,visit_if(on,t,a))

def finish(r: State) -> Array<U32>:
  (a,t) = r
  solve(100n,t,(a,True{}))

def rook(p: M.Pairing) -> Bool:
  match p:
    case M.Together{M.Rook{},_}: True{}
    case M.Together{_,M.Rook{}}: True{}
    case M.Apart{M.Rook{},_}: True{}
    case M.Apart{_,M.Rook{}}: True{}
    case _: False{}

def fill(on: Bool, +p: M.Pairing, c: Lower.Cache, book: Moves.Table, a: Array<U32>) -> Array<U32>:
  match on:
    case False{}: a
    case True{}: finish(tags(60n,Job{Pair.frame(25n,p),D.Layout{p,True{},25n},book,c},(a,Empty{})))

def labels(+p: M.Pairing, +c: Lower.Cache, book: Moves.Table) -> Array<U32>:
  fill(rook(p),p,c,book,Pair.ordinary(p,c))
