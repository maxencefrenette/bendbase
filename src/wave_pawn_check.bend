import Base
import ./pawn_sparse.bend as Sparse
import ./four_man_graph.bend as D
import ./fixed_moves.bend as Fast
import ./pending_edges.bend as J
import ./wave_walk.bend as Loop
import ./array_image.bend as A
import ./array_audit.bend as Audit
import ./pawn_cache.bend as B
import ./pawn_layers.bend as Layers
import ./pawn_reflection.bend as R
import ./four_man_layers.bend as G
import ./graph_profiles.bend as Q
import ./table_address.bend as Key
import ./table_layout.bend as Plane
import ./move_targets.bend as Moves
import ./wave_view.bend as V
import ./wave_seal.bend as S
import ./king_safety.bend as K

import ./sparse_moves.bend as Move
import ./pawn_links.bend as Links
import ./pawn_win.bend as Win
import ./pawn_value.bend as PV
import ./pawn_index.bend as PI
import ./pawn_sparse_index.bend as Z
import ./wave_pawn_reply.bend as Reply
import ./wave_reply.bend as H
import ./wave_scan.bend as Scan
import ./fixed_board.bend as Fixed
import ./fixed_target.bend as Check
import ./clock_profile.bend as P

# Each fixed pawn layout has a different set of zeroing moves.
# Stream these vertices, retaining just the proposed distance array.
type Job is Data:
  Job{storage: V.Layout, moves: Moves.Table, plane: Plane.Layout, stock: B.Stock}

def attempt(hint: H.Hint, +w: V.Layout, book: Moves.Table, c: Bool, s: PI.Layout, stock: B.Stock,
            k: Key.Key, +q: Fixed.Target, v: P.Profile, a: Array<U32>) -> S.Test:
  match hint:
    case None{}: (a,False{})
    case Some{True{}}: (a,Scan.win(v))
    case Some{False{}}: Scan.fixed(~B.Stock,~Reply.resolve,stock,w,q,Fast.load(~Links.Source,~J.Pending,~Links.step,~Links.land,Links.source(V.width(w),c,s,k),book,q,D.End{}),v,a)


def run(+w: V.Layout, book: Moves.Table, +c: Bool, +s: PI.Layout, +stock: B.Stock, +k: Key.Key,
        q: Fixed.Target, on: Bool, +v: P.Profile, a: Array<U32>) -> S.Test:
  match q on:
    case _ False{}: (a,V.drawn(v))
    case Fixed.Target{b,t,r,_} True{}:
      +target = {Fixed.Target{b,t,r,64} : Fixed.Target}
      attempt(Reply.suggest(stock,target,Win.plan(Z.layout(c,s),Scan.win(v),k)),w,book,c,s,stock,k,target,v,a)

def visit(on: Bool, w: V.Layout, book: Moves.Table, +c: Bool, +l: PI.Layout, stock: B.Stock, +k: Key.Key, v: P.Profile, a: Array<U32>) -> S.Test:
  match on:
    case False{}: (a,V.drawn(v))
    case True{}:
      +q = Z.target(c,l,k,64)
      run(w,book,c,l,stock,k,q,Check.active(~PV.legacy,True{},q),v,a)

def visited(+on: Bool, +w: V.Layout, +book: Moves.Table, +c: Bool, +l: PI.Layout, +stock: B.Stock, +k: Key.Key,
            +v: P.Profile, -a: Array<U32>) ->
    {visit(on,w,book,c,l,stock,k,v,a) ==
     run(w,book,c,l,stock,k,Z.target(c,l,k,64),Check.active(~PV.legacy,on,Z.target(c,l,k,64)),v,a) : S.Test}:
  match on:
    case False{}: {==}
    case True{}: {==}

def verify(w: V.Layout, book: Moves.Table, s: Plane.Layout, stock: B.Stock, +k: Key.Key, v: P.Profile, a: Array<U32>) -> S.Test:
  match s:
    case Plane.Layout{+c,Plane.FixedPawns{+l}}:
      visit(Z.candidate(c,l,k),w,book,c,l,stock,k,v,a)
    case Plane.Layout{_,Plane.Grouped{_,_}}: (a,False{})

def target(w: V.Layout, book: Moves.Table, s: Plane.Layout, stock: B.Stock, k: Key.Key, r: V.State) -> S.Test:
  (a,v) = r
  verify(w,book,s,stock,k,v,a)

def leaf(job: Job, +k: Key.Key, a: Array<U32>) -> S.Test:
  match job:
    case Job{+w,book,s,c}:
      target(w,book,s,c,k,V.get(V.scheme(w),Key.low(k),a))

def eligible(+v: P.Profile, w: V.Layout, book: Moves.Table, +c: Bool, +s: PI.Layout, +stock: B.Stock,
             +k: Key.Key, q: Fixed.Target, on: Bool) -> Bool:
  match q on:
    case _ False{}: True{}
    case Fixed.Target{b,t,r,_} True{}:
      +p = {Move.Pos{Fixed.as4(b),t,r,64,0n} : Move.Position}
      Scan.can(~B.Stock,~Reply.resolve,stock,Reply.pawn_try(stock,p,Win.plan(Z.layout(c,s),Scan.win(v),k)),Links.load(V.width(w),c,s,k,book,p))

def supported(+v: P.Profile, w: V.Layout, book: Moves.Table, s: Plane.Layout, stock: B.Stock, +k: Key.Key) -> Bool:
  match s:
    case Plane.Layout{+c,Plane.FixedPawns{+l}}:
      +q = Z.target(c,l,k,64)
      eligible(v, w,book,c,l,stock,k,q,Check.active(~PV.legacy,Z.candidate(c,l,k),q))
    case Plane.Layout{_,Plane.Grouped{_,_}}: False{}

def attempted(+hint: H.Hint, +won: Bool, +w: V.Layout, +book: Moves.Table, +c: Bool, +s: PI.Layout, +stock: B.Stock,
              +k: Key.Key, +q: Fixed.Target, +v: P.Profile, +m: A.Snapshot, yes: H.Sure(hint,won)) ->
    {attempt(hint,w,book,c,s,stock,k,q,v,A.restore(m)) == (A.restore(m),
      Scan.can(~B.Stock,~Reply.resolve,stock,hint,Links.load(V.width(w),c,s,k,book,Move.sparse(q))) &&
      Q.check(V.all(w,m),Layers.search(won,book,V.width(w),c,s,k,stock,Move.sparse(q)),Q.Rank{v})) : S.Test}:
  match hint:
    case None{}: {==}
    case Some{True{}}:
      %yes : {attempt(hint,w,book,c,s,stock,k,q,v,A.restore(m)) ==
        (A.restore(m),Q.check(V.all(w,m),Layers.search(_,book,V.width(w),c,s,k,stock,Move.sparse(q)),Q.Rank{v})) : S.Test}
      {==}
    case Some{False{}}:
      %yes : {attempt(hint,w,book,c,s,stock,k,q,v,A.restore(m)) == (A.restore(m),
        Scan.ready(~B.Stock,~Reply.resolve,stock,Links.load(V.width(w),c,s,k,book,Move.sparse(q))) &&
        Q.check(V.all(w,m),Layers.search(_,book,V.width(w),c,s,k,stock,Move.sparse(q)),Q.Rank{v})) : S.Test}
      %Equal.sym(J.Pending,Fast.load(~Links.Source,~J.Pending,~Links.step,~Links.land,Links.source(V.width(w),c,s,k),book,q,D.End{}),Links.load(V.width(w),c,s,k,book,Move.sparse(q)),
        Fast.loaded(~Links.Source,~J.Pending,~Links.step,~Links.land,Links.source(V.width(w),c,s,k),book,q,D.End{})) :
        {Scan.fixed(~B.Stock,~Reply.resolve,stock,w,q,_,v,A.restore(m)) == (A.restore(m),
          Scan.ready(~B.Stock,~Reply.resolve,stock,Links.load(V.width(w),c,s,k,book,Move.sparse(q))) &&
          Q.check(V.all(w,m),Scan.final(~B.Stock,~Sparse.read,stock,Move.sparse(q),Links.load(V.width(w),c,s,k,book,Move.sparse(q))),Q.Rank{v})) : S.Test}
      Equal.trans(S.Test,Scan.fixed(~B.Stock,~Reply.resolve,stock,w,q,Links.load(V.width(w),c,s,k,book,Move.sparse(q)),v,A.restore(m)),
        Scan.follow(~B.Stock,~Reply.resolve,stock,w,Move.sparse(q),Links.load(V.width(w),c,s,k,book,Move.sparse(q)),v,A.restore(m)),
        (A.restore(m),Scan.ready(~B.Stock,~Reply.resolve,stock,Links.load(V.width(w),c,s,k,book,Move.sparse(q))) &&
          Q.check(V.all(w,m),Scan.final(~B.Stock,~Sparse.read,stock,Move.sparse(q),Links.load(V.width(w),c,s,k,book,Move.sparse(q))),Q.Rank{v})),
        Scan.fixed_exact(~B.Stock,~Reply.resolve,stock,w,q,Links.load(V.width(w),c,s,k,book,Move.sparse(q)),v,m),
        Scan.followed(~B.Stock,~Reply.resolve,~Sparse.read,~Reply.resolved,stock,w,Move.sparse(q),Links.load(V.width(w),c,s,k,book,Move.sparse(q)),v,m))

def ran(+w: V.Layout, +book: Moves.Table, +c: Bool, +s: PI.Layout, +stock: B.Stock, +k: Key.Key,
        +q: Fixed.Target, +on: Bool, +v: P.Profile, +m: A.Snapshot) ->
    {run(w,book,c,s,stock,k,q,on,v,A.restore(m)) == (A.restore(m),
      eligible(v, w,book,c,s,stock,k,q,on) && Q.check(V.all(w,m),Layers.emit(Scan.win(v),book,V.width(w),c,s,64,stock,k,q,on),Q.Rank{v})) : S.Test}:
  match q on:
    case _ False{}:
      Equal.cong(Bool,S.Test,b => (A.restore(m),b),V.drawn(v),Q.check(V.all(w,m),G.Outside{},Q.Rank{v}),Scan.outside(v,V.all(w,m)))
    case Fixed.Target{+b,+t,+r,_} True{}:
      +p = {Move.Pos{Fixed.as4(b),t,r,64,0n} : Move.Position}
      +h = Win.plan(Z.layout(c,s),Scan.win(v),k)
      +target = {Fixed.Target{b,t,r,64} : Fixed.Target}
      %Equal.sym(H.Hint,Reply.suggest(stock,target,h),Reply.pawn_try(stock,p,h),
        Reply.suggested(stock,target,h)) :
        {attempt(_,w,book,c,s,stock,k,target,v,A.restore(m)) == (A.restore(m),
          eligible(v, w,book,c,s,stock,k,q,on) && Q.check(V.all(w,m),Layers.emit(Scan.win(v),book,V.width(w),c,s,64,stock,k,q,on),Q.Rank{v})) : S.Test}
      attempted(Reply.pawn_try(stock,p,h),Win.test(stock,p,h),w,book,c,s,stock,k,target,v,m,Reply.pawn_tried(stock,p,h))

def verified(+w: V.Layout, +book: Moves.Table, +s: Plane.Layout, +stock: B.Stock, +k: Key.Key, +v: P.Profile, +m: A.Snapshot) ->
    {verify(w,book,s,stock,k,v,A.restore(m)) == (A.restore(m),
      supported(v, w,book,s,stock,k) && Q.check(V.all(w,m),Layers.entry(Scan.win(v),book,V.width(w),s,64,stock,k),Q.Rank{v})) : S.Test}:
  match s:
    case Plane.Layout{+c,Plane.FixedPawns{+l}}:
      +q = Z.target(c,l,k,64)
      +on = Z.candidate(c,l,k)
      %Equal.sym(S.Test,visit(on,w,book,c,l,stock,k,v,A.restore(m)),run(w,book,c,l,stock,k,q,Check.active(~PV.legacy,on,q),v,A.restore(m)),visited(on,w,book,c,l,stock,k,v,A.restore(m))) :
        {_ == (A.restore(m),supported(v, w,book,s,stock,k) && Q.check(V.all(w,m),Layers.entry(Scan.win(v),book,V.width(w),s,64,stock,k),Q.Rank{v})) : S.Test}
      ran(w,book,c,l,stock,k,q,Check.active(~PV.legacy,on,q),v,m)
    case Plane.Layout{_,Plane.Grouped{_,_}}: {==}

def walk(n: Nat, bit: Key.Key, k: Key.Key, job: Job, state: S.State) -> S.Test:
  Loop.walk(~Job,~leaf,n,bit,k,job,state)

def check(+w: V.Layout, book: Moves.Table, s: Plane.Layout, c: B.Stock, a: Array<U32>) -> S.Test:
  walk(V.width(w),Key.one(),Key.zero(),Job{w,book,s,c},(a,None{}))

def entry(job: Job, +k: Key.Key, +m: A.Snapshot) -> Bool:
  match job:
    case Job{+w,+book,+s,+c}:
      supported(V.value(w,m,k), w,book,s,c,k) && Q.check(V.all(w,m),Layers.entry(Scan.win(V.value(w,m,k)),book,V.width(w),s,64,c,k),Q.Rank{V.value(w,m,k)})

def checked(n: Nat, +bit: Key.Key, +k: Key.Key, +job: Job, +m: A.Snapshot) -> Bool:
  match n:
    case 0n: entry(job,k,m)
    case 1n++j:
      +b = Key.double(bit)
      checked(j,b,k,job,m) && checked(j,b,Key.combine(k,bit),job,m)

def examined(+job: Job, +k: Key.Key, +m: A.Snapshot) ->
    {leaf(job,k,A.restore(m)) == (A.restore(m),entry(job,k,m)) : S.Test}:
  match job:
    case Job{+w,+book,+s,+c}:
      +z = V.scheme(w)
      +i = Key.low(k)
      +v = V.value(w,m,k)
      %Equal.sym(V.State,V.get(z,i,A.restore(m)),(A.restore(m),v),V.got(z,m,i)) :
        {target(w,book,s,c,k,_) == (A.restore(m),entry(job,k,m)) : S.Test}
      verified(w,book,s,c,k,v,m)

def walked(+n: Nat, +bit: Key.Key, +k: Key.Key, +r: Job, +m: A.Snapshot, +prev: Maybe<&2,Bool>) ->
    {walk(n,bit,k,r,(A.restore(m),prev)) == S.apply(prev,(A.restore(m),checked(n,bit,k,r,m))) : S.Test}:
  match n:
    case 0n:
      Equal.cong(S.Test,S.Test,x => S.apply(prev,x),leaf(r,k,A.restore(m)),(A.restore(m),entry(r,k,m)),examined(r,k,m))
    case 1n++j:
      +z = Key.double(bit)
      +i = Key.combine(k,bit)
      +l = checked(j,z,k,r,m)
      +b = checked(j,z,i,r,m)
      %Equal.sym(S.Test,walk(1n+j,bit,k,r,(A.restore(m),prev)),
        S.apply(prev,walk(j,z,i,r,S.left(walk(j,z,k,r,(A.restore(m),None{}))))),
        Loop.split(~Job,~leaf,j,bit,k,r,A.restore(m),prev)) :
        {_ == S.apply(prev,(A.restore(m),l && b)) : S.Test}
      %Equal.sym(S.Test,walk(j,z,k,r,(A.restore(m),None{})),(A.restore(m),l),walked(j,z,k,r,m,None{})) :
        {S.apply(prev,walk(j,z,i,r,S.left(_))) == S.apply(prev,(A.restore(m),l && b)) : S.Test}
      Equal.cong(S.Test,S.Test,x => S.apply(prev,x),
        walk(j,z,i,r,(A.restore(m),Some{l})),(A.restore(m),l && b),walked(j,z,i,r,m,Some{l}))

def parent(+all: Q.Ranks, +l: G.Graph, +r: G.Graph, +x: Q.Ranks, +y: Q.Ranks,
           left: {Audit.reference(all,l,x) == True{} : Bool}, right: {Audit.reference(all,r,y) == True{} : Bool}) ->
    {Audit.reference(all,G.partition(l,r),Q.join(x,y)) == True{} : Bool}:
  match l r:
    case G.Outside{} G.Outside{}: Audit.parent(all,G.Outside{},x,y,{==},left,right)
    case G.Outside{} G.Vertex{_,_,_}: Audit.parent(all,G.Partition{l,r},x,y,{==},left,right)
    case G.Outside{} G.Partition{_,_}: Audit.parent(all,G.Partition{l,r},x,y,{==},left,right)
    case G.Vertex{_,_,_} _: Audit.parent(all,G.Partition{l,r},x,y,{==},left,right)
    case G.Partition{_,_} _: Audit.parent(all,G.Partition{l,r},x,y,{==},left,right)

def trusted(+w: V.Layout, +book: Moves.Table, +s: Plane.Layout, +c: B.Stock, +k: Key.Key, +m: A.Snapshot,
            yes: {entry(Job{w,book,s,c},k,m) == True{} : Bool}) ->
    {Audit.reference(V.all(w,m),Layers.entry(Scan.win(V.value(w,m,k)),book,V.width(w),s,64,c,k),Q.Rank{V.value(w,m,k)}) == True{} : Bool}:
  +g = Layers.entry(Scan.win(V.value(w,m,k)),book,V.width(w),s,64,c,k)
  +t = V.all(w,m)
  +v = V.value(w,m,k)
  Audit.terminal(t,g,v,K.and_right(supported(V.value(w,m,k), w,book,s,c,k),Q.check(t,g,Q.Rank{v}),yes))

def certified(+n: Nat, +bit: Key.Key, +k: Key.Key, +w: V.Layout, +book: Moves.Table, +s: Plane.Layout, +c: B.Stock, +m: A.Snapshot,
    +yes: {checked(n,bit,k,Job{w,book,s,c},m) == True{} : Bool}) ->
    {Audit.reference(V.all(w,m),Layers.grow(book,n,V.tree(n,bit,k,w,m),bit,k,V.width(w),s,64,c),V.tree(n,bit,k,w,m)) == True{} : Bool}:
  match n:
    case 0n: trusted(w,book,s,c,k,m,yes)
    case 1n++j:
      +b = Key.double(bit)
      +i = Key.combine(k,bit)
      +r = {Job{w,book,s,c} : Job}
      +left = checked(j,b,k,r,m)
      +right = checked(j,b,i,r,m)
      +t = V.all(w,m)
      +q = V.tree(n,bit,k,w,m)
      +d = V.width(w)
      %Equal.sym(Q.Ranks,Q.child(False{},q),V.tree(j,b,k,w,m),V.subtree(False{},j,bit,k,w,m)) :
        {Audit.reference(t,G.partition(Layers.grow(book,j,_,b,k,d,s,64,c),Layers.grow(book,j,Q.child(True{},q),b,i,d,s,64,c)),q) == True{} : Bool}
      %Equal.sym(Q.Ranks,Q.child(True{},q),V.tree(j,b,i,w,m),V.subtree(True{},j,bit,k,w,m)) :
        {Audit.reference(t,G.partition(Layers.grow(book,j,V.tree(j,b,k,w,m),b,k,d,s,64,c),Layers.grow(book,j,_,b,i,d,s,64,c)),q) == True{} : Bool}
      parent(t,Layers.grow(book,j,V.tree(j,b,k,w,m),b,k,d,s,64,c),Layers.grow(book,j,V.tree(j,b,i,w,m),b,i,d,s,64,c),
        V.tree(j,b,k,w,m),V.tree(j,b,i,w,m),
        certified(j,b,k,w,book,s,c,m,K.and_left(left,right,yes)),
        certified(j,b,i,w,book,s,c,m,K.and_right(left,right,yes)))

def result(+w: V.Layout, book: Moves.Table, s: Plane.Layout, c: B.Stock, m: A.Snapshot) -> Bool:
  checked(V.width(w),Key.one(),Key.zero(),Job{w,book,s,c},m)

def accepted(+w: V.Layout, +book: Moves.Table, +s: Plane.Layout, +c: B.Stock, +m: A.Snapshot,
    valid: Moves.Good(64n,book), yes: {result(w,book,s,c,m) == True{} : Bool}) ->
    {Audit.reference(V.all(w,m),R.graph(V.all(w,m),V.width(w),s,c),V.all(w,m)) == True{} : Bool}:
  +n = V.width(w)
  +t = V.all(w,m)
  %Layers.grown(book,n,t,Key.one(),Key.zero(),n,s,64,c,valid) :
    {Audit.reference(t,_,t) == True{} : Bool}
  certified(n,Key.one(),Key.zero(),w,book,s,c,m,yes)
