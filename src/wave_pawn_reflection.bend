import Base
import ./array_image.bend as A
import ./array_audit.bend as Audit
import ./pawn_cache.bend as B
import ./pawn_layers.bend as Layers
import ./pawn_reflection.bend as R
import ./four_man_layers.bend as G
import ./graph_profiles.bend as Q
import ./table_address.bend as Key
import ./move_targets.bend as Moves
import ./wave_view.bend as V
import ./wave_seal.bend as S
import ./king_safety.bend as K

import ./wave_pawn_check.bend as C
import ./kvk_move.bend as Move
import ./square_range.bend as Range
import ./wave_map.bend as Path
import ./wdl_trie.bend as T

# Rook and pawn tables agree across files except where a player has
# castling rights. Recheck only those prefixes that can encode a right.
def walk(+e: Bool, +p: R.Reflection, n: Nat, untouched: Bool, +bit: Key.Key, +k: Key.Key, +job: C.Job, state: S.State) -> S.Test:
  match n untouched:
    case _ True{}:
      (a,prev) = state
      S.apply(prev,(a,R.block(e,n,bit,k,p)))
    case 0n False{}:
      (a,prev) = state
      S.apply(prev,C.leaf(job,k,a))
    case 1n++j False{}:
      (a,prev) = state
      +b = Key.double(bit)
      l = walk(e,p,j,R.clear(b,k),b,k,job,(a,None{}))
      S.apply(prev,walk(e,p,j,R.clear(b,Key.combine(k,bit)),b,Key.combine(k,bit),job,S.left(l)))

def checked(+e: Bool, +p: R.Reflection, n: Nat, untouched: Bool, +bit: Key.Key, +k: Key.Key, +job: C.Job, +m: A.Snapshot) -> Bool:
  match n untouched:
    case _ True{}: R.block(e,n,bit,k,p)
    case 0n False{}: C.entry(job,k,m)
    case 1n++j False{}:
      +b = Key.double(bit)
      checked(e,p,j,R.clear(b,k),b,k,job,m) && checked(e,p,j,R.clear(b,Key.combine(k,bit)),b,Key.combine(k,bit),job,m)

def walked(+e: Bool, +p: R.Reflection, +n: Nat, +untouched: Bool, +bit: Key.Key, +k: Key.Key, +r: C.Job, +m: A.Snapshot, +prev: Maybe<&2,Bool>) ->
    {walk(e,p,n,untouched,bit,k,r,(A.restore(m),prev)) == S.apply(prev,(A.restore(m),checked(e,p,n,untouched,bit,k,r,m))) : S.Test}:
  match n untouched:
    case _ True{}: {==}
    case 0n False{}:
      Equal.cong(S.Test,S.Test,x => S.apply(prev,x),C.leaf(r,k,A.restore(m)),(A.restore(m),C.entry(r,k,m)),C.examined(r,k,m))
    case 1n++j False{}:
      +z = Key.double(bit)
      +i = Key.combine(k,bit)
      +l = checked(e,p,j,R.clear(z,k),z,k,r,m)
      +b = checked(e,p,j,R.clear(z,i),z,i,r,m)
      %Equal.sym(S.Test,walk(e,p,j,R.clear(z,k),z,k,r,(A.restore(m),None{})),(A.restore(m),l),walked(e,p,j,R.clear(z,k),z,k,r,m,None{})) :
        {S.apply(prev,walk(e,p,j,R.clear(z,i),z,i,r,S.left(_))) == S.apply(prev,(A.restore(m),l && b)) : S.Test}
      Equal.cong(S.Test,S.Test,x => S.apply(prev,x),
        walk(e,p,j,R.clear(z,i),z,i,r,(A.restore(m),Some{l})),(A.restore(m),l && b),walked(e,p,j,R.clear(z,i),z,i,r,m,Some{l}))


def verify(+e: Bool, +p: R.Reflection, +n: Nat, +untouched: Bool, +bit: Key.Key, +k: Key.Key,
           +w: V.Layout, +book: Moves.Table, +c: B.Stock, +m: A.Snapshot, +valid: Moves.Good(64n,book),
           +ok: {checked(e,p,n,untouched,bit,k,C.Job{w,book,R.target(p),c},m) == True{} : Bool}) ->
    {R.verify(e,n,untouched,bit,k,p,V.width(w),c,V.all(w,m),V.tree(n,bit,k,w,m)) == True{} : Bool}:
  match n untouched:
    case _ True{}: ok
    case 0n False{}:
      +s = R.target(p)
      +d = V.width(w)
      +v = V.value(w,m,k)
      +fast = Q.immediate(Q.Rank{v})
      +g = Layers.entry(fast,book,d,s,64,c,k)
      +on = Layers.enabled(s,k)
      +eq = Equal.trans(G.Graph,g,Layers.read(fast,book,d,s,64,c,k,on),R.vertex(Q.Rank{v},d,s,c,k),
        Layers.entry_exact(fast,book,d,s,64,c,k),Layers.prepared(fast,book,on,d,s,64,c,k,valid))
      %eq : {Audit.reference(V.all(w,m),_,Q.Rank{v}) == True{} : Bool}
      C.trusted(w,book,s,c,k,m,ok)
    case 1n++j False{}:
      +b = Key.double(bit)
      +i = Key.combine(k,bit)
      +x = R.clear(b,k)
      +y = R.clear(b,i)
      +d = V.width(w)
      +r = {C.Job{w,book,R.target(p),c} : C.Job}
      +l = checked(e,p,j,x,b,k,r,m)
      +h = checked(e,p,j,y,b,i,r,m)
      +t = V.all(w,m)
      +q = V.tree(n,bit,k,w,m)
      %Equal.sym(Q.Ranks,Q.child(False{},q),V.tree(j,b,k,w,m),V.subtree(False{},j,bit,k,w,m)) :
        {R.verify(e,j,x,b,k,p,d,c,t,_) && R.verify(e,j,y,b,i,p,d,c,t,Q.child(True{},q)) == True{} : Bool}
      %Equal.sym(Q.Ranks,Q.child(True{},q),V.tree(j,b,i,w,m),V.subtree(True{},j,bit,k,w,m)) :
        {R.verify(e,j,x,b,k,p,d,c,t,V.tree(j,b,k,w,m)) && R.verify(e,j,y,b,i,p,d,c,t,_) == True{} : Bool}
      Range.holds(R.verify(e,j,x,b,k,p,d,c,t,V.tree(j,b,k,w,m)),R.verify(e,j,y,b,i,p,d,c,t,V.tree(j,b,i,w,m)),
        verify(e,p,j,x,b,k,w,book,c,m,valid,K.and_left(l,h,ok)),verify(e,p,j,y,b,i,w,book,c,m,valid,K.and_right(l,h,ok)))

def check(+p: R.Reflection, +w: V.Layout, book: Moves.Table, c: B.Stock, a: Array<U32>) -> S.Test:
  match p:
    case R.Reflection{+f,+r,False{},+s,+t}: (a,R.ordinary(R.enabled(V.width(w),f,r,s,t),V.width(w),p))
    case R.Reflection{+f,+r,True{},+s,+t}:
      +d = V.width(w)
      walk(R.reuse(d,f,r,s,t),p,d,False{},Key.one(),Key.zero(),C.Job{w,book,R.target(p),c},(a,None{}))

def result(+p: R.Reflection, +w: V.Layout, book: Moves.Table, c: B.Stock, m: A.Snapshot) -> Bool:
  match p:
    case R.Reflection{+f,+r,False{},+s,+t}: R.ordinary(R.enabled(V.width(w),f,r,s,t),V.width(w),p)
    case R.Reflection{+f,+r,True{},+s,+t}:
      +d = V.width(w)
      checked(R.reuse(d,f,r,s,t),p,d,False{},Key.one(),Key.zero(),C.Job{w,book,R.target(p),c},m)

def inspected(+p: R.Reflection, +w: V.Layout, +book: Moves.Table, +c: B.Stock, +m: A.Snapshot) ->
    {check(p,w,book,c,A.restore(m)) == (A.restore(m),result(p,w,book,c,m)) : S.Test}:
  match p:
    case R.Reflection{_,_,False{},_,_}: {==}
    case R.Reflection{+f,+r,True{},+s,+t}:
      +d = V.width(w)
      walked(R.reuse(d,f,r,s,t),p,d,False{},Key.one(),Key.zero(),C.Job{w,book,R.target(p),c},m,None{})

def accepted(+p: R.Reflection, +w: V.Layout, +book: Moves.Table, +c: B.Stock, +m: A.Snapshot,
    valid: Moves.Good(64n,book), ok: {result(p,w,book,c,m) == True{} : Bool}) ->
    {R.check(p,V.width(w),c,V.all(w,m)) == True{} : Bool}:
  match p:
    case R.Reflection{_,_,False{},_,_}: ok
    case R.Reflection{+f,+r,True{},+s,+t}:
      +d = V.width(w)
      verify(R.reuse(d,f,r,s,t),p,d,False{},Key.one(),Key.zero(),w,book,c,m,valid,ok)


# Check the two address maps independently of the piece placement.
# At each cut skipped by the checker, the profile subtrees must coincide.
def same(n: Nat, +bit: Key.Key, +k: Key.Key) -> Bool:
  match n:
    case 0n: U32.is_eq(Path.rook_pawn(False{},Key.low(k)),Path.rook_pawn(True{},Key.low(k)))
    case 1n++j:
      +b = Key.double(bit)
      same(j,b,k) && same(j,b,Key.combine(k,bit))

def linked(n: Nat, untouched: Bool, +bit: Key.Key, +k: Key.Key) -> Bool:
  match n untouched:
    case _ True{}: same(n,bit,k)
    case 0n False{}: True{}
    case 1n++j False{}:
      +b = Key.double(bit)
      +i = Key.combine(k,bit)
      linked(j,R.clear(b,k),b,k) && linked(j,R.clear(b,i),b,i)

def castle_frame(across: Bool, d: Nat) -> V.Layout: V.Layout{d,Path.RookPawn{across}}

def identical(+n: Nat, +bit: Key.Key, +k: Key.Key, +d: Nat, +m: A.Snapshot, +ok: {same(n,bit,k) == True{} : Bool}) ->
    {V.tree(n,bit,k,castle_frame(False{},d),m) == V.tree(n,bit,k,castle_frame(True{},d),m) : Q.Ranks}:
  match n:
    case 0n:
      +l = Path.rook_pawn(False{},Key.low(k))
      +r = Path.rook_pawn(True{},Key.low(k))
      Equal.cong(U32,Q.Ranks,i => Q.Rank{S.value(Path.size(Path.RookPawn{True{}}),m,i)},l,r,Move.eq_u32(l,r,ok))
    case 1n++j:
      +b = Key.double(bit)
      +i = Key.combine(k,bit)
      +l = same(j,b,k)
      +r = same(j,b,i)
      +v = castle_frame(False{},d)
      +w = castle_frame(True{},d)
      %identical(j,b,k,d,m,K.and_left(l,r,ok)) :
        {Q.join(V.tree(j,b,k,v,m),V.tree(j,b,i,v,m)) == Q.join(_,V.tree(j,b,i,w,m)) : Q.Ranks}
      %identical(j,b,i,d,m,K.and_right(l,r,ok)) :
        {Q.join(V.tree(j,b,k,v,m),V.tree(j,b,i,v,m)) == Q.join(V.tree(j,b,k,v,m),_) : Q.Ranks}
      {==}

def side(+n: Nat, +bit: Key.Key, +k: Key.Key, +d: Nat, +m: A.Snapshot, +h: Bool,
    step: R.Related(n,R.clear(Key.double(bit),T.next_prefix(h,bit,k)),Key.double(bit),T.next_prefix(h,bit,k),
      V.tree(n,Key.double(bit),T.next_prefix(h,bit,k),castle_frame(False{},d),m),
      V.tree(n,Key.double(bit),T.next_prefix(h,bit,k),castle_frame(True{},d),m))) ->
    R.Related(n,R.clear(Key.double(bit),T.next_prefix(h,bit,k)),Key.double(bit),T.next_prefix(h,bit,k),
      Q.child(h,V.tree(1n+n,bit,k,castle_frame(False{},d),m)),Q.child(h,V.tree(1n+n,bit,k,castle_frame(True{},d),m))):
  +b = Key.double(bit)
  +i = T.next_prefix(h,bit,k)
  +u = R.clear(b,i)
  +v = castle_frame(False{},d)
  +w = castle_frame(True{},d)
  %Equal.sym(Q.Ranks,Q.child(h,V.tree(1n+n,bit,k,v,m)),V.tree(n,b,i,v,m),V.subtree(h,n,bit,k,v,m)) :
    R.Related(n,u,b,i,_,Q.child(h,V.tree(1n+n,bit,k,w,m)))
  %Equal.sym(Q.Ranks,Q.child(h,V.tree(1n+n,bit,k,w,m)),V.tree(n,b,i,w,m),V.subtree(h,n,bit,k,w,m)) :
    R.Related(n,u,b,i,V.tree(n,b,i,v,m),_)
  step

def related(+n: Nat, +u: Bool, +bit: Key.Key, +k: Key.Key, +d: Nat, +m: A.Snapshot, +ok: {linked(n,u,bit,k) == True{} : Bool}) ->
    R.Related(n,u,bit,k,V.tree(n,bit,k,castle_frame(False{},d),m),V.tree(n,bit,k,castle_frame(True{},d),m)):
  match n u:
    case _ True{}: identical(n,bit,k,d,m,ok)
    case 0n False{}: Unit{}
    case 1n++j False{}:
      +b = Key.double(bit)
      +i = Key.combine(k,bit)
      +l = linked(j,R.clear(b,k),b,k)
      +r = linked(j,R.clear(b,i),b,i)
      (side(j,bit,k,d,m,False{},related(j,R.clear(b,k),b,k,d,m,K.and_left(l,r,ok))),
       side(j,bit,k,d,m,True{},related(j,R.clear(b,i),b,i,d,m,K.and_right(l,r,ok))))
