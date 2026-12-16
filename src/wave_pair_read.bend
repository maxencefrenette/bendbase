import Base
import ./four_man_material.bend as M
import ./wave_pair.bend as Pair
import ./officer_geometry.bend as Geo
import ./clock_profile.bend as P
import ./wave_walk.bend as Loop
import ./king_safety.bend as K
import ./array_image.bend as A
import ./capture_tables.bend as Lower
import ./four_man_graph.bend as D
import ./four_man_layers.bend as G
import ./four_man_sparse_edges.bend as E
import ./four_man_symmetry.bend as Match
import ./graph_profiles.bend as Q
import ./table_address.bend as Key
import ./move_targets.bend as Moves
import ./officer_atlas.bend as Atlas
import ./symmetric_profiles.bend as Sym
import ./wave_view.bend as V
import ./wave_seal.bend as S
import ./wave_pair_check.bend as C

# Specification of a streaming check. It talks about the immutable
# profile tree and one vertex at a time, never a stored graph.
type Request is Data:
  Req{flip: Bool, pair: M.Pairing, width: Nat, stock: Lower.Cache}

def job(r: Request, d: Nat) -> C.Job:
  match r:
    case Req{flip,p,n,c}: C.Job{flip,p,n,Moves.table(d),c}

def ready(v: P.Profile, +s: D.Layout, c: Lower.Cache, +k: Key.Key) -> Bool:
  C.supported(v,E.enabled(s,k),Moves.Empty{},s,c,k)

def vertex(+w: V.Layout, +s: D.Layout, +c: Lower.Cache, +k: Key.Key, +m: A.Snapshot) -> Bool:
  ready(V.value(w,m,k),s,c,k) && Q.check(V.all(w,m),Sym.vertex(Q.Rank{V.value(w,m,k)},s,c,k),Q.Rank{V.value(w,m,k)})

def accepted(+w: V.Layout, +s: D.Layout, +c: Lower.Cache, +k: Key.Key, +m: A.Snapshot, yes: {vertex(w,s,c,k,m) == True{} : Bool}) ->
    {Q.check(V.all(w,m),Sym.vertex(Q.Rank{V.value(w,m,k)},s,c,k),Q.Rank{V.value(w,m,k)}) == True{} : Bool}:
  K.and_right(ready(V.value(w,m,k),s,c,k),Q.check(V.all(w,m),Sym.vertex(Q.Rank{V.value(w,m,k)},s,c,k),Q.Rank{V.value(w,m,k)}),yes)

def inactive(+v: P.Profile, +s: D.Layout, +c: Lower.Cache, +k: Key.Key, no: {D.candidates(s,k) == False{} : Bool}) ->
    {ready(v,s,c,k) == True{} : Bool}:
  %Equal.sym(Bool,E.enabled(s,k),E.usable(D.candidates(s,k),u => E.position(s,k)),E.active(s,k)) :
    {C.supported(v,_,Moves.Empty{},s,c,k) == True{} : Bool}
  %Equal.sym(Bool,D.candidates(s,k),False{},no) :
    {C.supported(v,E.usable(_,u => E.position(s,k)),Moves.Empty{},s,c,k) == True{} : Bool}
  {==}

def resolved(use: Bool, +w: V.Layout, s: D.Layout, c: Lower.Cache, +k: Key.Key, +m: A.Snapshot) -> Bool:
  match use:
    case False{}: vertex(w,s,c,k,m)
    case True{}: Sym.swapped(s,k,V.all(w,m),Q.Rank{V.value(w,m,k)})

def supported(+use: Bool, +w: V.Layout, +s: D.Layout, +c: Lower.Cache, +k: Key.Key, +m: A.Snapshot,
    ok: {resolved(use,w,s,c,k,m) == True{} : Bool}) ->
    {Sym.resolve(use,Q.Rank{V.value(w,m,k)},V.all(w,m),s,c,k) == True{} : Bool}:
  match use:
    case False{}: accepted(w,s,c,k,m,ok)
    case True{}: ok

def primary(here: Bool, w: V.Layout, +s: D.Layout, c: Lower.Cache, +k: Key.Key, m: A.Snapshot) -> Bool:
  match here:
    case True{}: resolved(Sym.exchange(s,k),w,s,c,k,m)
    case False{}: Sym.coincident(s,k,Sym.target(s,k))

def other(aligned: Bool, w: V.Layout, s: D.Layout, c: Lower.Cache, k: Key.Key, m: A.Snapshot) -> Bool:
  match aligned:
    case True{}: True{}
    case False{}: vertex(w,s,c,k,m)

def entry(r: Request, +k: Key.Key, m: A.Snapshot) -> Bool:
  match r:
    case Req{False{},+p,+n,c}:
      +s = Geo.home(p,n)
      primary(Sym.direct(s,k),Pair.frame(n,p),s,c,k,m)
    case Req{True{},+p,+n,c}:
      +s = Geo.away(p,n,True{})
      other(Match.eligible(2,True{},s,Geo.home(p,n),k,k),Pair.frame(n,p),s,c,k,m)

def checked(n: Nat, +bit: Key.Key, +k: Key.Key, +r: Request, +m: A.Snapshot) -> Bool:
  match n:
    case 0n: entry(r,k,m)
    case 1n++j:
      +b = Key.double(bit)
      checked(j,b,k,r,m) && checked(j,b,Key.combine(k,bit),r,m)

def block(skip: Bool, n: Nat, bit: Key.Key, k: Key.Key, r: Request, m: A.Snapshot) -> Bool:
  match skip:
    case True{}: True{}
    case False{}: checked(n,bit,k,r,m)

def regions(+e: Bool, +flip: Bool, low: Nat, +n: Nat, +bit: Key.Key, +k: Key.Key, +r: Request, +m: A.Snapshot) -> Bool:
  match low n:
    case 0n _: block(e && Atlas.applies(flip,n,k),n,bit,k,r,m)
    case 1n+_ 0n: entry(r,k,m)
    case 1n++h 1n++j:
      +b = Key.double(bit)
      regions(e,flip,h,j,b,k,r,m) && regions(e,flip,h,j,b,Key.combine(k,bit),r,m)

def examined(+w: V.Layout, +d: Nat, +s: D.Layout, +c: Lower.Cache, +k: Key.Key, +m: A.Snapshot) ->
    {C.vertex(w,Moves.table(d),s,c,k,A.restore(m)) == (A.restore(m),vertex(w,s,c,k,m)) : S.Test}:
  +z = V.scheme(w)
  +i = Key.low(k)
  +g = Sym.vertex(Q.Rank{V.value(w,m,k)},s,c,k)
  +v = V.value(w,m,k)
  +on = E.enabled(s,k)
  +book = Moves.table(d)
  +q = E.target(s,k)
  %Equal.sym(V.State,V.get(z,i,A.restore(m)),(A.restore(m),v),V.got(z,m,i)) :
    {C.visit(D.candidates(s,k),w,book,s,c,k,_) == (A.restore(m),vertex(w,s,c,k,m)) : S.Test}
  %Equal.sym(S.Test,C.visit(D.candidates(s,k),w,book,s,c,k,(A.restore(m),v)),C.run(on,w,book,s,c,k,q,v,A.restore(m)),C.visited(D.candidates(s,k),w,book,s,c,k,v,A.restore(m))) :
    {_ == (A.restore(m),vertex(w,s,c,k,m)) : S.Test}
  %C.same(v,on,d,s,c,k) :
    {C.run(on,w,book,s,c,k,q,v,A.restore(m)) == (A.restore(m),_ && Q.check(V.all(w,m),g,Q.Rank{v})) : S.Test}
  %G.prepared(Q.immediate(Q.Rank{v}),d,s,c,k,on) :
    {C.run(on,w,book,s,c,k,q,v,A.restore(m)) == (A.restore(m),C.supported(v,on,book,s,c,k) && Q.check(V.all(w,m),_,Q.Rank{v})) : S.Test}
  C.ran(on,w,book,s,c,k,v,m)

def solved(+use: Bool, +w: V.Layout, +d: Nat, +s: D.Layout, +c: Lower.Cache, +k: Key.Key, +m: A.Snapshot) ->
    {C.resolve(use,w,Moves.table(d),s,c,k,A.restore(m)) == (A.restore(m),resolved(use,w,s,c,k,m)) : S.Test}:
  match use:
    case False{}: examined(w,d,s,c,k,m)
    case True{}:
      +z = V.scheme(w)
      +i = Key.low(k)
      +j = Sym.opposite(s,k)
      +v = V.value(w,m,k)
      %Equal.sym(V.State,V.get(z,i,A.restore(m)),(A.restore(m),v),V.got(z,m,i)) :
        {C.compare(w,s,k,_) == (A.restore(m),resolved(True{},w,s,c,k,m)) : S.Test}
      Equal.cong(V.State,S.Test,r => C.equal(Sym.distinct(s,k,j),v,r),V.read(w,j,A.restore(m)),
        (A.restore(m),Q.lookup(V.all(w,m),j)),V.read_exact(w,j,m))

def original(+here: Bool, +w: V.Layout, +d: Nat, +s: D.Layout, +c: Lower.Cache, +k: Key.Key, +m: A.Snapshot) ->
    {C.primary(here,w,Moves.table(d),s,c,k,A.restore(m)) == (A.restore(m),primary(here,w,s,c,k,m)) : S.Test}:
  match here:
    case True{}: solved(Sym.exchange(s,k),w,d,s,c,k,m)
    case False{}: {==}

def reflected(+same: Bool, +w: V.Layout, +d: Nat, +s: D.Layout, +c: Lower.Cache, +k: Key.Key, +m: A.Snapshot) ->
    {C.other(same,w,Moves.table(d),s,c,k,A.restore(m)) == (A.restore(m),other(same,w,s,c,k,m)) : S.Test}:
  match same:
    case True{}: {==}
    case False{}: examined(w,d,s,c,k,m)

def entered(+r: Request, +d: Nat, +k: Key.Key, +m: A.Snapshot) ->
    {C.leaf(job(r,d),k,A.restore(m)) == (A.restore(m),entry(r,k,m)) : S.Test}:
  match r:
    case Req{False{},+p,+n,+c}:
      +s = Geo.home(p,n)
      +book = Moves.table(d)
      +here = Sym.direct(s,k)
      %Equal.sym(S.Test,C.leaf(job(r,d),k,A.restore(m)),C.start(here,p,n,book,c,k,A.restore(m)),
        C.home_exact(D.candidates(s,k),p,n,book,c,k,A.restore(m),{==})) : {_ == (A.restore(m),entry(r,k,m)) : S.Test}
      Equal.trans(S.Test,C.start(here,p,n,book,c,k,A.restore(m)),C.primary(here,Pair.frame(n,p),book,s,c,k,A.restore(m)),
        (A.restore(m),entry(r,k,m)),C.started(Sym.direct(s,k),p,n,Moves.table(d),c,k,A.restore(m)),
        original(Sym.direct(s,k),Pair.frame(n,p),d,s,c,k,m))
    case Req{True{},+p,+n,+c}:
      +s = Geo.away(p,n,True{})
      +same = Match.eligible(2,True{},s,Geo.home(p,n),k,k)
      Equal.trans(S.Test,C.leaf(job(r,d),k,A.restore(m)),C.other(same,Pair.frame(n,p),Moves.table(d),s,c,k,A.restore(m)),
        (A.restore(m),entry(r,k,m)),C.away_exact(C.real(p,n,k),p,n,Moves.table(d),c,k,A.restore(m),{==}),
        reflected(same,Pair.frame(n,p),d,s,c,k,m))

def walked(+n: Nat, +bit: Key.Key, +k: Key.Key, +r: Request, +d: Nat, +m: A.Snapshot, +prev: Maybe<&2,Bool>) ->
    {C.walk(n,bit,k,job(r,d),(A.restore(m),prev)) == S.apply(prev,(A.restore(m),checked(n,bit,k,r,m))) : S.Test}:
  match n:
    case 0n:
      Equal.cong(S.Test,S.Test,x => S.apply(prev,x),C.leaf(job(r,d),k,A.restore(m)),(A.restore(m),entry(r,k,m)),entered(r,d,k,m))
    case 1n++j:
      +z = Key.double(bit)
      +i = Key.combine(k,bit)
      +l = checked(j,z,k,r,m)
      +b = checked(j,z,i,r,m)
      +g = job(r,d)
      %Equal.sym(S.Test,C.walk(1n+j,bit,k,g,(A.restore(m),prev)),
        S.apply(prev,C.walk(j,z,i,g,S.left(C.walk(j,z,k,g,(A.restore(m),None{}))))),
        Loop.split(~C.Job,~C.leaf,j,bit,k,g,A.restore(m),prev)) :
        {_ == S.apply(prev,(A.restore(m),l && b)) : S.Test}
      %Equal.sym(S.Test,C.walk(j,z,k,g,(A.restore(m),None{})),(A.restore(m),l),walked(j,z,k,r,d,m,None{})) :
        {S.apply(prev,C.walk(j,z,i,g,S.left(_))) == S.apply(prev,(A.restore(m),l && b)) : S.Test}
      Equal.cong(S.Test,S.Test,x => S.apply(prev,x),
        C.walk(j,z,i,g,(A.restore(m),Some{l})),(A.restore(m),l && b),walked(j,z,i,r,d,m,Some{l}))

def blocked(+skip: Bool, +n: Nat, +bit: Key.Key, +k: Key.Key, +r: Request, +d: Nat, +m: A.Snapshot, +prev: Maybe<&2,Bool>) ->
    {C.block(skip,n,bit,k,job(r,d),(A.restore(m),prev)) == S.apply(prev,(A.restore(m),block(skip,n,bit,k,r,m))) : S.Test}:
  match skip:
    case True{}: {==}
    case False{}: walked(n,bit,k,r,d,m,prev)

def grouped(+e: Bool, +flip: Bool, +low: Nat, +n: Nat, +bit: Key.Key, +k: Key.Key, +r: Request, +d: Nat, +m: A.Snapshot, +prev: Maybe<&2,Bool>) ->
    {C.groups(e,flip,low,n,bit,k,job(r,d),(A.restore(m),prev)) ==
      S.apply(prev,(A.restore(m),regions(e,flip,low,n,bit,k,r,m))) : S.Test}:
  match low n:
    case 0n _: blocked(e && Atlas.applies(flip,n,k),n,bit,k,r,d,m,prev)
    case 1n+_ 0n: walked(0n,bit,k,r,d,m,prev)
    case 1n++h 1n++j:
      +z = Key.double(bit)
      +i = Key.combine(k,bit)
      +l = regions(e,flip,h,j,z,k,r,m)
      +b = regions(e,flip,h,j,z,i,r,m)
      +g = job(r,d)
      %Equal.sym(S.Test,C.groups(e,flip,h,j,z,k,g,(A.restore(m),None{})),(A.restore(m),l),grouped(e,flip,h,j,z,k,r,d,m,None{})) :
        {S.apply(prev,C.groups(e,flip,h,j,z,i,g,S.left(_))) == S.apply(prev,(A.restore(m),l && b)) : S.Test}
      Equal.cong(S.Test,S.Test,x => S.apply(prev,x),
        C.groups(e,flip,h,j,z,i,g,(A.restore(m),Some{l})),(A.restore(m),l && b),grouped(e,flip,h,j,z,i,r,d,m,Some{l}))
