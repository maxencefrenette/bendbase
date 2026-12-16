import Base
import ./officer_safety.bend as Safety
import ./king_safety.bend as K
import ./four_man_index.bend as I
import ./wave_map.bend as Path
import ./four_man_sparse_index.bend as Sparse
import ./profile_table.bend as Profile
import ./fixed_moves.bend as Fast
import ./wave_walk.bend as Loop
import ./capture_tables.bend as Lower
import ./four_man_material.bend as M
import ./four_man_graph.bend as D
import ./four_man_layers.bend as G
import ./four_man_sparse_edges.bend as Edges
import ./four_man_symmetry.bend as Match
import ./table_address.bend as Key
import ./move_targets.bend as Moves
import ./officer_atlas.bend as Atlas
import ./symmetric_profiles.bend as Sym
import ./clock_profile.bend as P
import ./wave_view.bend as V
import ./wave_pair.bend as Pair
import ./wave_seal.bend as S

import ./pending_edges.bend as J
import ./sparse_moves.bend as Move
import ./officer_links.bend as Links
import ./officer_win.bend as Win
import ./wave_reply.bend as H
import ./wave_scan.bend as Scan
import ./fixed_board.bend as Fixed
import ./fixed_target.bend as Check
import ./material_weight.bend as W
import ./array_image.bend as A
import ./graph_profiles.bend as Q

def attempt(hint: H.Hint, w: V.Layout, book: Moves.Table, s: D.Layout, stock: Lower.Cache,
            k: Key.Key, +q: Fixed.Target, v: P.Profile, a: Array<U32>) -> S.Test:
  match hint:
    case None{}: (a,False{})
    case Some{True{}}: (a,Scan.win(v))
    case Some{False{}}: Scan.fixed(~Lower.Cache,~H.resolve,stock,w,q,Fast.load(~Edges.Source,~J.Pending,~Links.step,~Links.land,Links.source(s,k),book,q,D.End{}),v,a)

def run(on: Bool, w: V.Layout, book: Moves.Table, +s: D.Layout, +stock: Lower.Cache, +k: Key.Key,
        +q: Fixed.Target, +v: P.Profile, a: Array<U32>) -> S.Test:
  match on:
    case False{}: (a,V.drawn(v))
    case True{}: attempt(H.suggest(stock,q,Win.plan(Scan.win(v),s,k)),w,book,s,stock,k,q,v,a)

# An excluded address only needs its padding value checked.
def visit(on: Bool, w: V.Layout, book: Moves.Table, +s: D.Layout, stock: Lower.Cache, +k: Key.Key, r: V.State) -> S.Test:
  match on:
    case False{}:
      (a,v) = r
      (a,V.drawn(v))
    case True{}:
      (a,v) = r
      +q = Edges.target(s,k)
      run(Check.active(~W.single,True{},q),w,book,s,stock,k,q,v,a)

def visited(+on: Bool, +w: V.Layout, +book: Moves.Table, +s: D.Layout, +stock: Lower.Cache, +k: Key.Key,
            +v: P.Profile, -a: Array<U32>) ->
    {visit(on,w,book,s,stock,k,(a,v)) ==
     run(Check.active(~W.single,on,Edges.target(s,k)),w,book,s,stock,k,Edges.target(s,k),v,a) : S.Test}:
  match on:
    case False{}: {==}
    case True{}: {==}

def vertex(+w: V.Layout, book: Moves.Table, +s: D.Layout, stock: Lower.Cache, +k: Key.Key, a: Array<U32>) -> S.Test:
  visit(D.candidates(s,k),w,book,s,stock,k,V.get(V.scheme(w),Key.low(k),a))

def supported(+v: P.Profile, on: Bool, book: Moves.Table, +s: D.Layout, +stock: Lower.Cache, +k: Key.Key) -> Bool:
  match on:
    case False{}: True{}
    case True{}:
      +p = Edges.position(s,k)
      Scan.can(~Lower.Cache,~H.resolve,stock,H.officer_try(stock,p,Win.plan(Scan.win(v),s,k)),Links.load(s,k,book,p))

def attempted(+hint: H.Hint, +won: Bool, +w: V.Layout, +book: Moves.Table, +s: D.Layout, +stock: Lower.Cache,
              +k: Key.Key, +q: Fixed.Target, +v: P.Profile, +m: A.Snapshot, yes: H.Sure(hint,won)) ->
    {attempt(hint,w,book,s,stock,k,q,v,A.restore(m)) == (A.restore(m),
      Scan.can(~Lower.Cache,~H.resolve,stock,hint,Links.load(s,k,book,Move.sparse(q))) &&
      Q.check(V.all(w,m),G.search(won,book,s,k,stock,Move.sparse(q)),Q.Rank{v})) : S.Test}:
  match hint:
    case None{}: {==}
    case Some{True{}}:
      %yes : {attempt(hint,w,book,s,stock,k,q,v,A.restore(m)) ==
        (A.restore(m),Q.check(V.all(w,m),G.search(_,book,s,k,stock,Move.sparse(q)),Q.Rank{v})) : S.Test}
      {==}
    case Some{False{}}:
      %yes : {attempt(hint,w,book,s,stock,k,q,v,A.restore(m)) == (A.restore(m),
        Scan.ready(~Lower.Cache,~H.resolve,stock,Links.load(s,k,book,Move.sparse(q))) &&
        Q.check(V.all(w,m),G.search(_,book,s,k,stock,Move.sparse(q)),Q.Rank{v})) : S.Test}
      %Equal.sym(J.Pending,Fast.load(~Edges.Source,~J.Pending,~Links.step,~Links.land,Links.source(s,k),book,q,D.End{}),Links.load(s,k,book,Move.sparse(q)),
        Fast.loaded(~Edges.Source,~J.Pending,~Links.step,~Links.land,Links.source(s,k),book,q,D.End{})) :
        {Scan.fixed(~Lower.Cache,~H.resolve,stock,w,q,_,v,A.restore(m)) == (A.restore(m),
          Scan.ready(~Lower.Cache,~H.resolve,stock,Links.load(s,k,book,Move.sparse(q))) &&
          Q.check(V.all(w,m),Scan.final(~Lower.Cache,~Edges.read,stock,Move.sparse(q),Links.load(s,k,book,Move.sparse(q))),Q.Rank{v})) : S.Test}
      Equal.trans(S.Test,Scan.fixed(~Lower.Cache,~H.resolve,stock,w,q,Links.load(s,k,book,Move.sparse(q)),v,A.restore(m)),
        Scan.follow(~Lower.Cache,~H.resolve,stock,w,Move.sparse(q),Links.load(s,k,book,Move.sparse(q)),v,A.restore(m)),
        (A.restore(m),Scan.ready(~Lower.Cache,~H.resolve,stock,Links.load(s,k,book,Move.sparse(q))) &&
          Q.check(V.all(w,m),Scan.final(~Lower.Cache,~Edges.read,stock,Move.sparse(q),Links.load(s,k,book,Move.sparse(q))),Q.Rank{v})),
        Scan.fixed_exact(~Lower.Cache,~H.resolve,stock,w,q,Links.load(s,k,book,Move.sparse(q)),v,m),
        Scan.followed(~Lower.Cache,~H.resolve,~Edges.read,~H.resolved,stock,w,Move.sparse(q),Links.load(s,k,book,Move.sparse(q)),v,m))

def ran(+on: Bool, +w: V.Layout, +book: Moves.Table, +s: D.Layout, +stock: Lower.Cache, +k: Key.Key, +v: P.Profile, +m: A.Snapshot) ->
    {run(on,w,book,s,stock,k,Edges.target(s,k),v,A.restore(m)) == (A.restore(m),
      supported(v, on,book,s,stock,k) && Q.check(V.all(w,m),G.read(Scan.win(v),book,s,stock,k,on),Q.Rank{v})) : S.Test}:
  match on:
    case False{}:
      Equal.cong(Bool,S.Test,b => (A.restore(m),b),V.drawn(v),Q.check(V.all(w,m),G.Outside{},Q.Rank{v}),Scan.outside(v,V.all(w,m)))
    case True{}:
      +p = Edges.position(s,k)
      +h = Win.plan(Scan.win(v),s,k)
      +target = Edges.target(s,k)
      %Equal.sym(H.Hint,H.suggest(stock,target,h),H.officer_try(stock,p,h),
        H.suggested(stock,target,h)) :
        {attempt(_,w,book,s,stock,k,target,v,A.restore(m)) == (A.restore(m),
          supported(v, on,book,s,stock,k) && Q.check(V.all(w,m),G.read(Scan.win(v),book,s,stock,k,on),Q.Rank{v})) : S.Test}
      attempted(H.officer_try(stock,p,h),Win.test(stock,p,h),w,book,s,stock,k,target,v,m,H.officer_tried(stock,p,h))

def same(+v: P.Profile, +on: Bool, +d: Nat, +s: D.Layout, +c: Lower.Cache, +k: Key.Key) ->
    {supported(v, on,Moves.table(d),s,c,k) == supported(v, on,Moves.Empty{},s,c,k) : Bool}:
  match on:
    case False{}: {==}
    case True{}:
      +p = Edges.position(s,k)
      +x = Links.load(s,k,Moves.table(d),p)
      +y = Links.load(s,k,Moves.Empty{},p)
      +z = Edges.pending(s,D.raw(s,k),Move.rows(p))
      Equal.cong(J.Pending,Bool,xs => Scan.can(~Lower.Cache,~H.resolve,c,H.officer_try(c,p,Win.plan(Scan.win(v),s,k)),xs),x,y,
        Equal.trans(J.Pending,x,z,y,Links.loaded(s,k,Moves.table(d),Moves.valid(d)),Equal.sym(J.Pending,y,z,Links.loaded(s,k,Moves.Empty{},Unit{}))))

def equal(on: Bool, p: P.Profile, r: V.State) -> S.Test:
  (a,q) = r
  (a,on && Profile.equal(p,q))

def compare(w: V.Layout, +s: D.Layout, +k: Key.Key, r: V.State) -> S.Test:
  (a,p) = r
  +j = Sym.opposite(s,k)
  equal(Sym.distinct(s,k,j),p,V.read(w,j,a))

def resolve(use: Bool, +w: V.Layout, book: Moves.Table, s: D.Layout, stock: Lower.Cache, +k: Key.Key, a: Array<U32>) -> S.Test:
  match use:
    case False{}: vertex(w,book,s,stock,k,a)
    case True{}: compare(w,s,k,V.get(V.scheme(w),Key.low(k),a))

def primary(here: Bool, w: V.Layout, book: Moves.Table, +s: D.Layout, stock: Lower.Cache, +k: Key.Key, a: Array<U32>) -> S.Test:
  match here:
    case True{}: resolve(Sym.exchange(s,k),w,book,s,stock,k,a)
    case False{}: (a,Sym.coincident(s,k,Sym.target(s,k)))

def other(same: Bool, w: V.Layout, book: Moves.Table, s: D.Layout, stock: Lower.Cache, k: Key.Key, a: Array<U32>) -> S.Test:
  match same:
    case True{}: (a,True{})
    case False{}: vertex(w,book,s,stock,k,a)

# In the original orientation the same validity test chooses between
# the padding value and a board, for both the proposal and its check.
def local(+p: M.Pairing, +n: Nat, book: Moves.Table, stock: Lower.Cache, k: Key.Key, raw: U32, r: V.State) -> S.Test:
  (a,v) = r
  +q = Sparse.target(p,True{},raw)
  run(Check.active(~W.single,True{},q),Pair.frame(n,p),book,D.Layout{p,True{},n},stock,k,q,v,a)

def own(on: Bool, +p: M.Pairing, +n: Nat, book: Moves.Table, stock: Lower.Cache, k: Key.Key, +raw: U32, a: Array<U32>) -> S.Test:
  match on:
    case False{}: (a,True{})
    case True{}:
      local(p,n,book,stock,k,raw,V.fetch(True{},Path.representative(raw,I.ordered_pair(p)),a))

def local_exact(+p: M.Pairing, +n: Nat, +book: Moves.Table, +stock: Lower.Cache, +k: Key.Key, r: V.State) ->
    {local(p,n,book,stock,k,I.unpacked(n,Key.low(k)),r) ==
     visit(True{},Pair.frame(n,p),book,D.Layout{p,True{},n},stock,k,r) : S.Test}:
  (a,v) = r
  {==}

def same_row(+on: Bool, +p: M.Pairing, +n: Nat, +book: Moves.Table, +stock: Lower.Cache, +k: Key.Key, a: Array<U32>) ->
    {own(on,p,n,book,stock,k,I.unpacked(n,Key.low(k)),a) ==
     visit(on,Pair.frame(n,p),book,D.Layout{p,True{},n},stock,k,
       V.fetch(on,Path.representative(I.unpacked(n,Key.low(k)),I.ordered_pair(p)),a)) : S.Test}:
  match on:
    case False{}: {==}
    case True{}: local_exact(p,n,book,stock,k,V.fetch(on,Path.representative(I.unpacked(n,Key.low(k)),I.ordered_pair(p)),a))

def turn(swapped: Bool, +p: M.Pairing, +n: Nat, book: Moves.Table, stock: Lower.Cache, +k: Key.Key, a: Array<U32>) -> S.Test:
  match swapped:
    case False{}:
      +raw = I.unpacked(n,Key.low(k))
      own(Path.playable(p,True{},raw),p,n,book,stock,k,raw,a)
    case True{}: compare(Pair.frame(n,p),D.Layout{p,True{},n},k,V.get(V.scheme(Pair.frame(n,p)),Key.low(k),a))

def start(here: Bool, +p: M.Pairing, +n: Nat, book: Moves.Table, stock: Lower.Cache, +k: Key.Key, a: Array<U32>) -> S.Test:
  match here:
    case True{}: turn(Sym.exchange(D.Layout{p,True{},n},k),p,n,book,stock,k,a)
    case False{}:
      +s = {D.Layout{p,True{},n} : D.Layout}
      (a,Sym.coincident(s,k,Sym.target(s,k)))

def turned(+swap: Bool, +p: M.Pairing, +n: Nat, +book: Moves.Table, +stock: Lower.Cache, +k: Key.Key, a: Array<U32>) ->
    {turn(swap,p,n,book,stock,k,a) == resolve(swap,Pair.frame(n,p),book,D.Layout{p,True{},n},stock,k,a) : S.Test}:
  match swap:
    case False{}: same_row(Path.playable(p,True{},I.unpacked(n,Key.low(k))),p,n,book,stock,k,a)
    case True{}: {==}

def started(+here: Bool, +p: M.Pairing, +n: Nat, +book: Moves.Table, +stock: Lower.Cache, +k: Key.Key, a: Array<U32>) ->
    {start(here,p,n,book,stock,k,a) == primary(here,Pair.frame(n,p),book,D.Layout{p,True{},n},stock,k,a) : S.Test}:
  match here:
    case False{}: {==}
    case True{}: turned(Sym.exchange(D.Layout{p,True{},n},k),p,n,book,stock,k,a)

# A single pairing determines the storage order and both player views.
# Carry it once, so board decoding can share work with the label read.
type Job is Data:
  Job{flip: Bool, pair: M.Pairing, width: Nat, book: Moves.Table, cache: Lower.Cache}

def home(on: Bool, +p: M.Pairing, +n: Nat, book: Moves.Table, stock: Lower.Cache, +k: Key.Key, a: Array<U32>) -> S.Test:
  match on:
    case False{}: (a,True{})
    case True{}: start(Sym.direct(D.Layout{p,True{},n},k),p,n,book,stock,k,a)

def padding(+s: D.Layout, +k: Key.Key, +ok: {D.candidates(s,k) == False{} : Bool}) ->
    {Sym.direct(s,k) == True{} : Bool}:
  +raw = D.frame(s,k)
  +x = Atlas.triangle(raw) || U32.is_ne(U32.shrn(raw,25n),0)
  %Equal.sym(Bool,D.candidates(s,k),False{},ok) : {x || Bool.not(_) == True{} : Bool}
  Safety.true_right(x)

def home_exact(+on: Bool, +p: M.Pairing, +n: Nat, +book: Moves.Table, +stock: Lower.Cache, +k: Key.Key, -a: Array<U32>,
    +ok: {D.candidates(D.Layout{p,True{},n},k) == on : Bool}) ->
    {home(on,p,n,book,stock,k,a) == start(Sym.direct(D.Layout{p,True{},n},k),p,n,book,stock,k,a) : S.Test}:
  match on:
    case True{}: {==}
    case False{}:
      +s = {D.Layout{p,True{},n} : D.Layout}
      +raw = D.frame(s,k)
      %Equal.sym(Bool,Sym.direct(s,k),True{},padding(s,k,ok)) : {(a,True{}) == start(_,p,n,book,stock,k,a) : S.Test}
      %Equal.sym(Bool,Sym.exchange(s,k),False{},Sym.excluded(s,k,ok)) : {(a,True{}) == turn(_,p,n,book,stock,k,a) : S.Test}
      %Equal.sym(Bool,D.candidates(s,k),False{},ok) : {(a,True{}) == own(_,p,n,book,stock,k,raw,a) : S.Test}
      {==}

# Equal king fields normally mean padding. Check for an encoded
# castling position on either side before comparing the two boards.
def real(+p: M.Pairing, +n: Nat, +k: Key.Key) -> Bool:
  D.candidates(D.Layout{p,False{},n},k) || D.candidates(D.Layout{p,True{},n},k)

def away(on: Bool, +p: M.Pairing, +n: Nat, book: Moves.Table, stock: Lower.Cache, +k: Key.Key, a: Array<U32>) -> S.Test:
  match on:
    case False{}: (a,True{})
    case True{}:
      +s = {D.Layout{p,False{},n} : D.Layout}
      other(Match.eligible(2,True{},s,D.Layout{p,True{},n},k,k),Pair.frame(n,p),book,s,stock,k,a)

def empty(+same: Bool, +p: M.Pairing, +n: Nat, +book: Moves.Table, +stock: Lower.Cache, +k: Key.Key, -a: Array<U32>,
    +ok: {real(p,n,k) == False{} : Bool}) ->
    {(a,True{}) == other(same,Pair.frame(n,p),book,D.Layout{p,False{},n},stock,k,a) : S.Test}:
  match same:
    case True{}: {==}
    case False{}:
      +s = {D.Layout{p,False{},n} : D.Layout}
      +t = {D.Layout{p,True{},n} : D.Layout}
      +w = Pair.frame(n,p)
      +raw = I.unpacked(n,Key.low(k))
      +b = D.candidates(s,k)
      +c = D.candidates(t,k)
      %Equal.sym(Bool,b,False{},K.or_left(b,c,ok)) : {(a,True{}) == visit(_,w,book,s,stock,k,V.get(V.scheme(w),Key.low(k),a)) : S.Test}
      %Equal.sym(Bool,c,False{},K.or_right(b,c,ok)) :
        {(a,True{}) == visit(False{},w,book,s,stock,k,V.fetch(_,Path.representative(raw,I.ordered_pair(p)),a)) : S.Test}
      {==}

def away_exact(+on: Bool, +p: M.Pairing, +n: Nat, +book: Moves.Table, +stock: Lower.Cache, +k: Key.Key, -a: Array<U32>,
    +ok: {real(p,n,k) == on : Bool}) ->
    {away(on,p,n,book,stock,k,a) == other(Match.eligible(2,True{},D.Layout{p,False{},n},D.Layout{p,True{},n},k,k),Pair.frame(n,p),book,D.Layout{p,False{},n},stock,k,a) : S.Test}:
  match on:
    case False{}: empty(Match.eligible(2,True{},D.Layout{p,False{},n},D.Layout{p,True{},n},k,k),p,n,book,stock,k,a,ok)
    case True{}: {==}

def leaf(job: Job, +i: Key.Key, a: Array<U32>) -> S.Test:
  match job:
    case Job{False{},+p,+n,book,c}:
      +s = {D.Layout{p,True{},n} : D.Layout}
      home(D.candidates(s,i),p,n,book,c,i,a)
    case Job{True{},+p,+n,book,c}: away(real(p,n,i),p,n,book,c,i,a)

def walk(n: Nat, bit: Key.Key, k: Key.Key, job: Job, state: S.State) -> S.Test:
  Loop.walk(~Job,~leaf,n,bit,k,job,state)

def block(skip: Bool, len: Nat, bit: Key.Key, i: Key.Key, job: Job, state: S.State) -> S.Test:
  match skip:
    case True{}:
      (a,prev) = state
      S.apply(prev,(a,True{}))
    case False{}: walk(len,bit,i,job,state)

def groups(+e: Bool, +flip: Bool, low: Nat, +len: Nat, +bit: Key.Key, +i: Key.Key, +job: Job, state: S.State) -> S.Test:
  match low len:
    case 0n _: block(e && Atlas.applies(flip,len,i),len,bit,i,job,state)
    case 1n+_ 0n: walk(0n,bit,i,job,state)
    case 1n++h 1n++d:
      (a,prev) = state
      +stride = Key.double(bit)
      l = groups(e,flip,h,d,stride,i,job,(a,None{}))
      S.apply(prev,groups(e,flip,h,d,stride,Key.combine(i,bit),job,S.left(l)))

def primary_job(+n: Nat, +p: M.Pairing, book: Moves.Table, c: Lower.Cache) -> Job:
  Job{False{},p,n,book,c}

def mirror_job(+n: Nat, +p: M.Pairing, book: Moves.Table, c: Lower.Cache) -> Job:
  Job{True{},p,n,book,c}

def check(e: Bool, +n: Nat, p: M.Pairing, book: Moves.Table, c: Lower.Cache, a: Array<U32>) -> S.Test:
  groups(e,False{},13n,n,Key.one(),Key.zero(),primary_job(n,p,book,c),(a,None{}))

def mirror(e: Bool, +n: Nat, p: M.Pairing, book: Moves.Table, c: Lower.Cache, a: Array<U32>) -> S.Test:
  groups(e,True{},13n,n,Key.one(),Key.zero(),mirror_job(n,p,book,c),(a,None{}))
