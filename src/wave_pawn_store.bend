import Base
import ./table_slice.bend as Slice
import ./pawn_cache.bend as B
import ./pawn_index.bend as Index
import ./pawn_reflection.bend as R
import ./table_layout.bend as I
import ./paired_pawn_slices.bend as Pair
import ./wdl_trie.bend as T

# An en-passant capture is available on the first ply only. One certified
# page supplies both the ordinary answer and the following quiet ply.
def Scores(+w: Nat, +s: I.Layout, +t: T.Table) -> Data:
  Sigma<&2,&2,B.Valid(w,s,64,0n,t),_ => B.Valid(w,s,64,1n,t)>

def put(+w: Nat, +l: I.Layout, +r: I.Layout, +t: T.Table, c: B.Stock, b: B.Book) -> B.Book:
  Pair.targets(I.ep_targets(l),w,l,r,c,t,t,Pair.record(w,l,r,64,64,t,b))

def Both(+w: Nat, +l: I.Layout, +r: I.Layout, +t: T.Table) -> Data:
  Sigma<&2,&2,Scores(w,l,t),_ => Scores(w,r,t)>

def saved(+w: Nat, +l: I.Layout, +r: I.Layout, +t: T.Table, +c: B.Stock, +b: B.Book, sound: B.Sound(c),
    both: Both(w,l,r,t), good: B.Good(b)) -> B.Good(put(w,l,r,t,c,b)):
  (left,right) = both
  (+a,x) = left
  (+d,y) = right
  Pair.targets_good(I.ep_targets(l),w,l,r,c,t,t,Pair.record(w,l,r,64,64,t,b),a,d,x,y,sound,Pair.recorded(w,l,r,64,64,t,b,a,d,good))

def file(c: Bool, +s: Index.Layout) -> R.Reflection:
  R.Reflection{1,False{},c,s,Index.across(s)}

def both(c: Bool, s: Index.Layout, other: Index.Layout) -> R.Reflection:
  R.Reflection{3,True{},c,s,Index.across(other)}

def extra(also: Bool, +w: Nat, +c: Bool, +s: Index.Layout, other: Index.Layout, t: T.Table, stock: B.Stock, b: B.Book) -> B.Book:
  match also:
    case False{}: b
    case True{}: put(w,R.target(file(c,s)),R.target(both(c,s,other)),t,stock,b)

def Extra(also: Bool, w: Nat, +c: Bool, +s: Index.Layout, other: Index.Layout, t: T.Table) -> Data:
  match also:
    case False{}: Unit
    case True{}: Both(w,R.target(file(c,s)),R.target(both(c,s,other)),t)

def added(+also: Bool, +w: Nat, +c: Bool, +s: Index.Layout, +other: Index.Layout, +t: T.Table, +stock: B.Stock, +b: B.Book,
    sound: B.Sound(stock), valid: Extra(also,w,c,s,other,t), good: B.Good(b)) -> B.Good(extra(also,w,c,s,other,t,stock,b)):
  match also:
    case False{}: good
    case True{}: saved(w,R.target(file(c,s)),R.target(both(c,s,other)),t,stock,b,sound,valid,good)

def store(also: Bool, +w: Nat, +c: Bool, +s: Index.Layout, +other: Index.Layout, t: T.Table, u: T.Table, +stock: B.Stock, b: B.Book) -> B.Book:
  +p = Pair.pair(c,s,other)
  extra(also,w,c,s,other,u,stock,put(w,R.source(p),R.target(p),t,stock,b))

def Valid(+also: Bool, +w: Nat, +c: Bool, +s: Index.Layout, +other: Index.Layout, t: T.Table, u: T.Table) -> Data:
  +p = Pair.pair(c,s,other)
  Sigma<&2,&2,Both(w,R.source(p),R.target(p),t),_ => Extra(also,w,c,s,other,u)>

def valid(+also: Bool, +w: Nat, +c: Bool, +s: Index.Layout, +other: Index.Layout, +t: T.Table, +u: T.Table, +stock: B.Stock, +b: B.Book,
    +sound: B.Sound(stock), entries: Valid(also,w,c,s,other,t,u), good: B.Good(b)) ->
    B.Good(store(also,w,c,s,other,t,u,stock,b)):
  (first,second) = entries
  +p = Pair.pair(c,s,other)
  +l = R.source(p)
  +r = R.target(p)
  added(also,w,c,s,other,u,stock,put(w,l,r,t,stock,b),sound,second,saved(w,l,r,t,stock,b,sound,first,good))

# If exchanging the pawn colors gives the same layout, keep just one
# directory entry. Its en-passant replies use the same next-ply proof.
def single(xs: List<&2,U32>, +w: Nat, +s: I.Layout, +t: T.Table, +c: B.Stock, b: B.Book) -> B.Book:
  match xs:
    case Nil{}: Slice.put(I.slice_id(s),64,B.Slice{w,s,64,t},b)
    case +ep <> rest:
      a = Pair.sweep(w,s,ep,c,t)
      single(rest,w,s,t,c,Slice.store(I.slice_id(s),w,s,ep,a,b))

def single_good(+xs: List<&2,U32>, +w: Nat, +s: I.Layout, +t: T.Table, +c: B.Stock, +b: B.Book,
    +sound: B.Sound(c), +ok: Scores(w,s,t), good: B.Good(b)) -> B.Good(single(xs,w,s,t,c,b)):
  match xs:
    case Nil{}:
      (zero,_) = ok
      Slice.put_good(I.slice_id(s),64,B.Slice{w,s,64,t},b,zero,good)
    case +ep <> +rest:
      (+zero,+one) = ok
      +a = Pair.sweep(w,s,ep,c,t)
      valid = Pair.swept(w,s,ep,c,t,one,sound)
      single_good(rest,w,s,t,c,Slice.store(I.slice_id(s),w,s,ep,a,b),sound,(zero,one),Slice.stored(I.slice_id(s),w,s,ep,a,b,valid,good))

def place(also: Bool, w: Nat, c: Bool, s: Index.Layout, other: Maybe<&2,Index.Layout>, t: T.Table, u: T.Table, stock: B.Stock, b: B.Book) -> B.Book:
  match other:
    case Some{p}: store(also,w,c,s,p,t,u,stock,b)
    case None{}:
      +l = {I.Layout{c,I.FixedPawns{s}} : I.Layout}
      single(I.ep_targets(l),w,l,t,stock,b)

def Placed(also: Bool, w: Nat, c: Bool, s: Index.Layout, other: Maybe<&2,Index.Layout>, t: T.Table, u: T.Table) -> Data:
  match other:
    case Some{p}: Valid(also,w,c,s,p,t,u)
    case None{}: Scores(w,I.Layout{c,I.FixedPawns{s}},t)

def placed(+also: Bool, +w: Nat, +c: Bool, +s: Index.Layout, +other: Maybe<&2,Index.Layout>, +t: T.Table, +u: T.Table, +stock: B.Stock, +b: B.Book,
    sound: B.Sound(stock), entries: Placed(also,w,c,s,other,t,u), good: B.Good(b)) ->
    B.Good(place(also,w,c,s,other,t,u,stock,b)):
  match other:
    case Some{+p}: valid(also,w,c,s,p,t,u,stock,b,sound,entries,good)
    case None{}:
      +l = {I.Layout{c,I.FixedPawns{s}} : I.Layout}
      single_good(I.ep_targets(l),w,l,t,stock,b,sound,entries,good)
