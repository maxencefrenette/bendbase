import Base
import ./wave_rows.bend as Rows
import ./array_image.bend as A
import ./capture_tables.bend as Lower
import ./clock_profile.bend as P
import ./four_man_material.bend as M
import ./four_man_graph.bend as D
import ./four_man_layers.bend as G
import ./four_man_symmetry.bend as Match
import ./four_man_index.bend as Index
import ./profile_table.bend as Profile
import ./graph_profiles.bend as Q
import ./table_address.bend as Key
import ./officer_atlas.bend as Atlas
import ./officer_geometry.bend as Geo
import ./symmetric_profiles.bend as Sym
import ./mirror_profiles.bend as Mirror
import ./wave_page.bend as B
import ./wave_view.bend as V
import ./wave_pair.bend as Pair
import ./wave_pair_read.bend as R
import ./king_safety.bend as K
import ./kvk_move.bend as Move
import ./square_range.bend as Range

# Proof for the two possible army orientations of one set of scores.
def plan(flip: Bool, p: M.Pairing, w: Nat) -> Sym.Plan:
  match flip:
    case False{}: Sym.Original{}
    case True{}: Sym.Reflected{Geo.home(p,w)}

def request(+flip: Bool, +p: M.Pairing, +w: Nat, c: Lower.Cache) -> R.Request:
  R.Req{flip,p,w,c}

def read(+p: M.Pairing, +w: Nat, +m: A.Snapshot, +j: U32) ->
    {Q.lookup(V.all(Pair.frame(w,p),m),j) == V.value(Pair.frame(w,p),m,D.slot_address(Geo.home(p,w),Key.small(j))) : P.Profile}:
  +s = Geo.home(p,w)
  +v = Pair.frame(w,p)
  %Equal.sym(Key.Key,D.slot_address(s,Key.small(j)),D.address(s,Key.small(j)),D.addressed(s,Key.small(j))) : {Q.lookup(V.all(v,m),j) == V.value(v,m,_) : P.Profile}
  V.lookup(w,Key.one(),Key.zero(),v,m,j)

def same_location(+p: M.Pairing, +w: Nat, +k: Key.Key, +j: U32, +m: A.Snapshot,
    aligned: {Sym.eligible(Geo.home(p,w),k,j) == True{} : Bool},
    same_key: {U32.is_eq(Sym.label(Geo.home(p,w),k),Sym.label(Geo.home(p,w),D.slot_address(Geo.home(p,w),Key.small(j)))) == True{} : Bool}) ->
    {Profile.equal(V.value(Pair.frame(w,p),m,k),Q.lookup(V.all(Pair.frame(w,p),m),j)) == True{} : Bool}:
  +s = Geo.home(p,w)
  +u = Pair.frame(w,p)
  +a = D.slot_address(s,Key.small(j))
  +v = V.value(u,m,k)
  +f = Sym.transform(s,k)
  +eq = K.and_right(Sym.direct(s,a),Match.eligible(f,False{},s,s,k,a),aligned)
  %Equal.sym(P.Profile,Q.lookup(V.all(u,m),j),V.value(u,m,a),read(p,w,m,j)) :
    {Profile.equal(v,_) == True{} : Bool}
  %Match.same_candidates(f,False{},s,s,k,a,eq) :
    {Profile.equal(v,V.select(_,B.Pair{},m,Rows.entry(m,Sym.label(s,a)))) == True{} : Bool}
  %Move.eq_u32(Sym.label(s,k),Sym.label(s,a),same_key) :
    {Profile.equal(v,V.select(D.candidates(s,k),B.Pair{},m,Rows.entry(m,_))) == True{} : Bool}
  Sym.equal_self(v)

def alias(+p: M.Pairing, +w: Nat, +k: Key.Key, +m: A.Snapshot,
    +ok: {Sym.coincident(Geo.home(p,w),k,Sym.target(Geo.home(p,w),k)) == True{} : Bool}) ->
    {Sym.alias(Geo.home(p,w),k,V.all(Pair.frame(w,p),m),Q.Rank{V.value(Pair.frame(w,p),m,k)}) == True{} : Bool}:
  +s = Geo.home(p,w)
  +u = Pair.frame(w,p)
  +j = Sym.target(s,k)
  +on = Sym.eligible(s,k,j)
  +test = U32.is_eq(Sym.label(s,k),Sym.label(s,D.slot_address(s,Key.small(j))))
  +v = V.value(u,m,k)
  +yes = K.and_left(on,test,ok)
  Range.holds(on,Profile.equal(v,Q.lookup(V.all(u,m),j)),yes,same_location(p,w,k,j,m,yes,K.and_right(on,test,ok)))

def primary(+here: Bool, +p: M.Pairing, +w: Nat, +c: Lower.Cache, +k: Key.Key, +m: A.Snapshot,
    ok: {R.primary(here,Pair.frame(w,p),Geo.home(p,w),c,k,m) == True{} : Bool}) ->
    {Sym.original(here,Geo.home(p,w),c,k,V.all(Pair.frame(w,p),m),Q.Rank{V.value(Pair.frame(w,p),m,k)}) == True{} : Bool}:
  match here:
    case True{}: R.supported(Sym.exchange(Geo.home(p,w),k),Pair.frame(w,p),Geo.home(p,w),c,k,m,ok)
    case False{}: alias(p,w,k,m,ok)

def other(+same: Bool, +p: M.Pairing, +w: Nat, +c: Lower.Cache, +k: Key.Key, +m: A.Snapshot,
    ok: {R.other(same,Pair.frame(w,p),Geo.away(p,w,True{}),c,k,m) == True{} : Bool}) ->
    {Sym.mirror(same,Geo.away(p,w,True{}),c,k,V.all(Pair.frame(w,p),m),Q.Rank{V.value(Pair.frame(w,p),m,k)}) == True{} : Bool}:
  match same:
    case True{}: {==}
    case False{}: R.accepted(Pair.frame(w,p),Geo.away(p,w,True{}),c,k,m,ok)

def test(+flip: Bool, +n: Nat, +bit: Key.Key, +k: Key.Key, +p: M.Pairing, +w: Nat, +c: Lower.Cache, +m: A.Snapshot) -> Bool:
  +u = Pair.frame(w,p)
  Sym.verify(plan(flip,p,w),n,bit,k,Geo.away(p,w,flip),c,V.all(u,m),V.tree(n,bit,k,u,m))

def Verified(flip: Bool, n: Nat, bit: Key.Key, k: Key.Key, p: M.Pairing, w: Nat, c: Lower.Cache, m: A.Snapshot) -> Data:
  {test(flip,n,bit,k,p,w,c,m) == True{} : Bool}

def leaf(+flip: Bool, +bit: Key.Key, +k: Key.Key, +p: M.Pairing, +w: Nat, +c: Lower.Cache, +m: A.Snapshot,
    ok: {R.entry(request(flip,p,w,c),k,m) == True{} : Bool}) -> Verified(flip,0n,bit,k,p,w,c,m):
  match flip:
    case False{}: primary(Sym.direct(Geo.home(p,w),k),p,w,c,k,m,ok)
    case True{}: other(Match.eligible(2,True{},Geo.away(p,w,True{}),Geo.home(p,w),k,k),p,w,c,k,m,ok)

def join(+flip: Bool, +d: Nat, +bit: Key.Key, +k: Key.Key, +p: M.Pairing, +w: Nat, +c: Lower.Cache, +m: A.Snapshot,
    l: Verified(flip,d,Key.double(bit),k,p,w,c,m), r: Verified(flip,d,Key.double(bit),Key.combine(k,bit),p,w,c,m)) ->
    Verified(flip,1n+d,bit,k,p,w,c,m):
  +u = Pair.frame(w,p)
  +a = V.all(u,m)
  +b = Key.double(bit)
  +j = Key.combine(k,bit)
  +s = Geo.away(p,w,flip)
  +g = plan(flip,p,w)
  +t = V.tree(1n+d,bit,k,u,m)
  +x = V.tree(d,b,k,u,m)
  +y = V.tree(d,b,j,u,m)
  %Equal.sym(Q.Ranks,Q.child(False{},t),x,V.subtree(False{},d,bit,k,u,m)) :
    {Sym.verify(g,d,b,k,s,c,a,_) && Sym.verify(g,d,b,j,s,c,a,Q.child(True{},t)) == True{} : Bool}
  %Equal.sym(Q.Ranks,Q.child(True{},t),y,V.subtree(True{},d,bit,k,u,m)) :
    {Sym.verify(g,d,b,k,s,c,a,x) && Sym.verify(g,d,b,j,s,c,a,_) == True{} : Bool}
  Range.holds(test(flip,d,b,k,p,w,c,m),test(flip,d,b,j,p,w,c,m),l,r)

def checked(+flip: Bool, +n: Nat, +bit: Key.Key, +k: Key.Key, +p: M.Pairing, +w: Nat, +c: Lower.Cache, +m: A.Snapshot,
    +ok: {R.checked(n,bit,k,request(flip,p,w,c),m) == True{} : Bool}) -> Verified(flip,n,bit,k,p,w,c,m):
  match n:
    case 0n: leaf(flip,bit,k,p,w,c,m,ok)
    case 1n++d:
      +b = Key.double(bit)
      +j = Key.combine(k,bit)
      +req = request(flip,p,w,c)
      +l = R.checked(d,b,k,req,m)
      +r = R.checked(d,b,j,req,m)
      join(flip,d,bit,k,p,w,c,m,
        checked(flip,d,b,k,p,w,c,m,K.and_left(l,r,ok)),
        checked(flip,d,b,j,p,w,c,m,K.and_right(l,r,ok)))


# In a block covered by the shared atlas, a direct entry is outside
# the layout. Every other entry aliases an independently checked one.
def fast(+here: Bool, +p: M.Pairing, +w: Nat, +c: Lower.Cache, +k: Key.Key, +m: A.Snapshot,
    ok: {Sym.fast(here,Geo.home(p,w),k) == True{} : Bool}) ->
    {R.primary(here,Pair.frame(w,p),Geo.home(p,w),c,k,m) == True{} : Bool}:
  match here:
    case False{}: ok
    case True{}:
      +s = Geo.home(p,w)
      +u = Pair.frame(w,p)
      +no = K.not_true(D.candidates(s,k),ok)
      %Equal.sym(Bool,Sym.exchange(s,k),False{},Sym.excluded(s,k,no)) :
        {R.resolved(_,u,s,c,k,m) == True{} : Bool}
      %Equal.sym(Bool,R.ready(V.value(u,m,k),s,c,k),True{},R.inactive(V.value(u,m,k),s,c,k,no)) :
        {_ && Q.check(V.all(u,m),Sym.vertex(Q.Rank{V.value(u,m,k)},s,c,k),Q.Rank{V.value(u,m,k)}) == True{} : Bool}
      %Equal.sym(G.Graph,Sym.vertex(Q.Rank{V.value(u,m,k)},s,c,k),G.Outside{},Sym.unused(Q.Rank{V.value(u,m,k)},s,c,k,no)) :
        {Q.check(V.all(u,m),_,Q.Rank{V.value(u,m,k)}) == True{} : Bool}
      %Equal.sym(Bool,D.candidates(s,k),False{},no) :
        {Q.check(V.all(u,m),G.Outside{},Q.Rank{V.select(_,B.Pair{},m,Rows.entry(m,Sym.label(s,k)))}) == True{} : Bool}
      {==}

def ready(+n: Nat, +bit: Key.Key, +k: Key.Key, +p: M.Pairing, +w: Nat, +c: Lower.Cache, +m: A.Snapshot,
    +ok: {Sym.ready(n,bit,k,Geo.home(p,w)) == True{} : Bool}) -> Verified(False{},n,bit,k,p,w,c,m):
  match n:
    case 0n: leaf(False{},bit,k,p,w,c,m,fast(Sym.direct(Geo.home(p,w),k),p,w,c,k,m,ok))
    case 1n++d:
      +b = Key.double(bit)
      +j = Key.combine(k,bit)
      +s = Geo.home(p,w)
      +l = Sym.ready(d,b,k,s)
      +r = Sym.ready(d,b,j,s)
      join(False{},d,bit,k,p,w,c,m,
        ready(d,b,k,p,w,c,m,K.and_left(l,r,ok)),
        ready(d,b,j,p,w,c,m,K.and_right(l,r,ok)))

def covered(+flip: Bool, +n: Nat, +bit: Key.Key, +k: Key.Key, +p: M.Pairing, +w: Nat, +c: Lower.Cache, +m: A.Snapshot,
    ok: {Atlas.block(flip,Index.ordered_pair(p),w,n,bit,k) == True{} : Bool}) -> Verified(flip,n,bit,k,p,w,c,m):
  match flip:
    case False{}: ready(n,bit,k,p,w,c,m,Sym.common(n,bit,k,p,w,ok))
    case True{}:
      +u = Pair.frame(w,p)
      Mirror.verified(n,bit,k,Geo.away(p,w,True{}),Geo.home(p,w),c,V.all(u,m),V.tree(n,bit,k,u,m),
        Mirror.common(n,bit,k,p,w,ok))

def block(+e: Bool, +used: Bool, +flip: Bool, +n: Nat, +bit: Key.Key, +k: Key.Key, +p: M.Pairing, +w: Nat, +c: Lower.Cache, +m: A.Snapshot,
    valid: Atlas.Valid(e,Atlas.check(used,flip,Index.ordered_pair(p),w,n,bit,k)),
    ok: {R.block(e && used,n,bit,k,request(flip,p,w,c),m) == True{} : Bool}) -> Verified(flip,n,bit,k,p,w,c,m):
  match e used:
    case False{} _: checked(flip,n,bit,k,p,w,c,m,ok)
    case True{} False{}: checked(flip,n,bit,k,p,w,c,m,ok)
    case True{} True{}: covered(flip,n,bit,k,p,w,c,m,valid)

def regions(+e: Bool, +flip: Bool, +low: Nat, +n: Nat, +bit: Key.Key, +k: Key.Key, +p: M.Pairing, +w: Nat, +c: Lower.Cache, +m: A.Snapshot,
    +valid: Atlas.Valid(e,Atlas.verify(flip,Index.ordered_pair(p),w,low,n,bit,k)),
    +ok: {R.regions(e,flip,low,n,bit,k,request(flip,p,w,c),m) == True{} : Bool}) -> Verified(flip,n,bit,k,p,w,c,m):
  match low n:
    case 0n _: block(e,Atlas.applies(flip,n,k),flip,n,bit,k,p,w,c,m,valid,ok)
    case 1n+_ 0n: leaf(flip,bit,k,p,w,c,m,ok)
    case 1n++i 1n++d:
      +b = Key.double(bit)
      +j = Key.combine(k,bit)
      +req = request(flip,p,w,c)
      +l = R.regions(e,flip,i,d,b,k,req,m)
      +r = R.regions(e,flip,i,d,b,j,req,m)
      +a = Atlas.verify(flip,Index.ordered_pair(p),w,i,d,b,k)
      +z = Atlas.verify(flip,Index.ordered_pair(p),w,i,d,b,j)
      join(flip,d,bit,k,p,w,c,m,
        regions(e,flip,i,d,b,k,p,w,c,m,Atlas.left(e,a,z,valid),K.and_left(l,r,ok)),
        regions(e,flip,i,d,b,j,p,w,c,m,Atlas.right(e,a,z,valid),K.and_right(l,r,ok)))

def result(+e: Bool, +flip: Bool, +w: Nat, +p: M.Pairing, c: Lower.Cache, m: A.Snapshot) -> Bool:
  R.regions(e,flip,13n,w,Key.one(),Key.zero(),request(flip,p,w,c),m)

def accept(+e: Bool, +flip: Bool, +w: Nat, +p: M.Pairing, +c: Lower.Cache, +m: A.Snapshot,
    valid: Atlas.Valid(e,Atlas.group(flip,Index.ordered_pair(p),w)),
    ok: {result(e,flip,w,p,c,m) == True{} : Bool}) ->
    {Sym.root(plan(flip,p,w),w,Geo.away(p,w,flip),c,V.all(Pair.frame(w,p),m)) == True{} : Bool}:
  regions(e,flip,13n,w,Key.one(),Key.zero(),p,w,c,m,valid,ok)
