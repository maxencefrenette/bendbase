import Base
import ./wave_rows.bend as Rows
import ./three_man_index.bend as Count
import ./wave_pack.bend as Pack
import ./wave_map.bend as Path
import ./array_image.bend as A
import ./capture_tables.bend as Lower
import ./four_man_material.bend as M
import ./four_man_graph.bend as D
import ./four_man_index.bend as Index
import ./table_address.bend as Key
import ./wdl_trie.bend as T
import ./move_targets.bend as Moves
import ./officer_atlas.bend as Atlas
import ./symmetric_profiles.bend as Sym
import ./graph_profiles.bend as Q
import ./board_symmetry.bend as Board
import ./wave_seal.bend as S
import ./wave_page.bend as B
import ./wave_view.bend as V
import ./wave_pair.bend as Pair
import ./wave_pair_check.bend as C
import ./wave_pair_read.bend as R
import ./wave_pair_proof.bend as Proof
import ./wave_rights.bend as Rights
import ./king_safety.bend as K
import ./square_range.bend as Range

def first(a: Atlas.Checks, p: M.Pairing) -> Bool:
  Atlas.use(a,False{},Index.ordered_pair(p))

def second(a: Atlas.Checks, p: M.Pairing) -> Bool:
  Atlas.use(a,True{},Index.ordered_pair(p))

def other(single: Bool, e: Bool, w: Nat, p: M.Pairing, book: Moves.Table, c: Lower.Cache, r: S.Test) -> S.Test:
  match single:
    case True{}: r
    case False{}:
      (a,ok) = r
      S.combine(ok,C.mirror(e,w,p,book,c,a))

def inspect(+a: Atlas.Checks, single: Bool, +w: Nat, +p: M.Pairing, +book: Moves.Table, +c: Lower.Cache, x: Array<U32>) -> S.Test:
  other(single,second(a,p),w,p,book,c,C.check(first(a,p),w,p,book,c,x))

def seal(s: B.Size, t: B.Page, r: S.Test) -> S.Test:
  (x,ok) = r
  S.combine(ok,S.audit(s,t,x))

def audit(s: B.Size, a: Atlas.Checks, single: Bool, w: Nat, p: M.Pairing, book: Moves.Table, c: Lower.Cache, t: B.Page, x: Array<U32>) -> S.Test:
  seal(s,t,inspect(a,single,w,p,book,c,x))

def geometry(+n: Nat) -> Bool: Nat.is_eq(n,64n) && Board.checked(n)

def choose(ok: Bool, w: Nat, p: M.Pairing, t: B.Page) -> Maybe<&2,T.Table>:
  match ok:
    case False{}: None{}
    case True{}: Some{V.table(Pair.frame(w,p),t)}

def finish(geo: Bool, w: Nat, p: M.Pairing, t: B.Page, r: S.Test) -> Maybe<&2,T.Table>:
  (_,ok) = r
  choose(ok && geo,w,p,t)

def pack(geo: Bool, s: B.Size, a: Atlas.Checks, single: Bool, +w: Nat, +p: M.Pairing, book: Moves.Table, c: Lower.Cache, +t: B.Page, x: Array<U32>) -> Maybe<&2,T.Table>:
  +n = Sym.squares(w)
  finish(geo,w,p,t,Rows.outer(n,n,S.left(audit(s,a,single,w,p,book,c,t,x))))

def assemble(geo: Bool, s: B.Size, a: Atlas.Checks, single: Bool, w: Nat, p: M.Pairing, book: Moves.Table, c: Lower.Cache,
    r: Array<U32> & B.Page) -> Maybe<&2,T.Table>:
  (x,t) = r
  pack(geo,s,a,single,w,p,book,c,t,x)

def propose(+p: M.Pairing, +c: Lower.Cache, +book: Moves.Table) -> Array<U32> & B.Page:
  Pack.build(B.Pair{},Pair.layout(p),Rights.labels(p,c,book))

# Check the board symmetries and compute the move targets only once
# for a batch. The same immutable pages serve every material pair.
type Aid is Data:
  Aid{book: Moves.Table, valid: Bool}

def prepare(w: Nat, depth: Nat) -> Aid:
  Aid{Moves.table(depth),geometry(Sym.squares(w))}

def make(full: Bool, a: Atlas.Checks, single: Bool, w: Nat, +p: M.Pairing, +c: Lower.Cache, help: Aid,
    solve: @+x:M.Pairing -> @+y:Lower.Cache -> @+z:Moves.Table -> Array<U32> & B.Page) -> Maybe<&2,T.Table>:
  match full help:
    case False{} _: None{}
    case True{} Aid{+book,geo}:
      assemble(geo,B.Pair{},a,single,w,p,book,c,solve(p,c,book))

def shared(a: Atlas.Checks, single: Bool, +w: Nat, p: M.Pairing, c: Lower.Cache, help: Aid) -> Maybe<&2,T.Table>:
  make(Nat.is_eq(w,25n),a,single,w,p,c,help,propose)

def generate(a: Atlas.Checks, single: Bool, +w: Nat, p: M.Pairing, c: Lower.Cache) -> Maybe<&2,T.Table>:
  shared(a,single,w,p,c,prepare(w,Nat.min(w,6n)))

def reflected(single: Bool, e: Bool, w: Nat, p: M.Pairing, c: Lower.Cache, m: A.Snapshot) -> Bool:
  match single:
    case True{}: True{}
    case False{}: Proof.result(e,True{},w,p,c,m)

def examined(+a: Atlas.Checks, single: Bool, +w: Nat, +p: M.Pairing, +c: Lower.Cache, +m: A.Snapshot) -> Bool:
  Proof.result(first(a,p),False{},w,p,c,m) && reflected(single,second(a,p),w,p,c,m)

def sealed(+s: B.Size, t: B.Page, m: A.Snapshot) -> Bool:
  S.checked(B.depth(s),Key.one(),Key.zero(),s,t,m)

def checked(s: B.Size, a: Atlas.Checks, single: Bool, w: Nat, p: M.Pairing, c: Lower.Cache, t: B.Page, +m: A.Snapshot) -> Bool:
  examined(a,single,w,p,c,m) && sealed(s,t,m)

def also(+single: Bool, +e: Bool, +w: Nat, +p: M.Pairing, +d: Nat, +c: Lower.Cache, +m: A.Snapshot, +ok: Bool) ->
    {other(single,e,w,p,Moves.table(d),c,(A.restore(m),ok)) ==
      (A.restore(m),ok && reflected(single,e,w,p,c,m)) : S.Test}:
  match single ok:
    case True{} False{}: {==}
    case True{} True{}: {==}
    case False{} +flag:
      +j = Proof.request(True{},p,w,c)
      Equal.cong(S.Test,S.Test,x => S.combine(flag,x),
        C.mirror(e,w,p,Moves.table(d),c,A.restore(m)),(A.restore(m),Proof.result(e,True{},w,p,c,m)),
        R.grouped(e,True{},13n,w,Key.one(),Key.zero(),j,d,m,None{}))

def inspected(+a: Atlas.Checks, +single: Bool, +w: Nat, +p: M.Pairing, +d: Nat, +c: Lower.Cache, +m: A.Snapshot) ->
    {inspect(a,single,w,p,Moves.table(d),c,A.restore(m)) == (A.restore(m),examined(a,single,w,p,c,m)) : S.Test}:
  +e = first(a,p)
  +book = Moves.table(d)
  +ok = Proof.result(e,False{},w,p,c,m)
  %Equal.sym(S.Test,C.check(e,w,p,book,c,A.restore(m)),(A.restore(m),ok),
    R.grouped(e,False{},13n,w,Key.one(),Key.zero(),Proof.request(False{},p,w,c),d,m,None{})) :
    {other(single,second(a,p),w,p,book,c,_) == (A.restore(m),examined(a,single,w,p,c,m)) : S.Test}
  also(single,second(a,p),w,p,d,c,m,ok)

def audited(+s: B.Size, +a: Atlas.Checks, +single: Bool, +w: Nat, +p: M.Pairing, +d: Nat, +c: Lower.Cache, +t: B.Page, +m: A.Snapshot) ->
    {audit(s,a,single,w,p,Moves.table(d),c,t,A.restore(m)) == (A.restore(m),checked(s,a,single,w,p,c,t,m)) : S.Test}:
  +ok = examined(a,single,w,p,c,m)
  %Equal.sym(S.Test,inspect(a,single,w,p,Moves.table(d),c,A.restore(m)),(A.restore(m),ok),inspected(a,single,w,p,d,c,m)) :
    {seal(s,t,_) == (A.restore(m),ok && sealed(s,t,m)) : S.Test}
  Equal.cong(S.Test,S.Test,z => S.combine(ok,z),S.audit(s,t,A.restore(m)),(A.restore(m),sealed(s,t,m)),S.audited(s,t,m))


def Other(single: Bool, +w: Nat, p: M.Pairing, t: T.Table) -> Data:
  match single:
    case True{}: Unit
    case False{}: D.Valid(D.Layout{p,False{},w},100n,0n,t)

def Good(single: Bool, +w: Nat, +p: M.Pairing, r: Maybe<&2,T.Table>) -> Data:
  match r:
    case None{}: Unit
    case Some{+t}: Sigma<&2,&2,D.Valid(D.Layout{p,True{},w},100n,0n,t),_ => Other(single,w,p,t)>

def same(+s: B.Size, +w: V.Layout, +t: B.Page, +m: A.Snapshot, size: {s == Path.size(V.scheme(w)) : B.Size}, ok: S.Good(s,t,m)) ->
    S.Good(Path.size(V.scheme(w)),t,m):
  %size : S.Good(_,t,m)
  ok

def white(+e: Bool, +w: Nat, +p: M.Pairing, +c: Lower.Cache, +m: A.Snapshot,
    valid: Atlas.Valid(e,Atlas.group(False{},Index.ordered_pair(p),w)),
    ok: {Proof.result(e,False{},w,p,c,m) == True{} : Bool}, geom: {geometry(Sym.squares(w)) == True{} : Bool}) ->
    {Sym.accepts(Sym.squares(w),w,p,True{},c,V.all(Pair.frame(w,p),m)) == True{} : Bool}:
  +v = V.all(Pair.frame(w,p),m)
  Range.holds(Sym.root(Sym.Original{},w,D.Layout{p,True{},w},c,v),geometry(Sym.squares(w)),
    Proof.accept(e,False{},w,p,c,m,valid,ok),geom)

def project(+owner: Bool, +w: Nat, +p: M.Pairing, +t: B.Page, +m: A.Snapshot,
    ready: Rows.Verified(m), seal: S.Good(Path.size(V.scheme(Pair.frame(w,p))),t,m), proof: D.Valid(D.Layout{p,owner,w},100n,0n,Q.project(100n,V.all(Pair.frame(w,p),m)))) ->
    D.Valid(D.Layout{p,owner,w},100n,0n,V.table(Pair.frame(w,p),t)):
  V.valid(D.slot(D.Layout{p,owner,w},100n,0n),Pair.frame(w,p),t,m,ready,seal,proof)

def black(+single: Bool, +e: Bool, +w: Nat, +p: M.Pairing, +c: Lower.Cache, +t: B.Page, +m: A.Snapshot,
    base: Lower.Good(c), valid: Atlas.Valid(e,Atlas.group(True{},Index.ordered_pair(p),w)), ready: Rows.Verified(m), seal: S.Good(Path.size(V.scheme(Pair.frame(w,p))),t,m),
    first_ok: {Sym.accepts(Sym.squares(w),w,p,True{},c,V.all(Pair.frame(w,p),m)) == True{} : Bool},
    ok: {reflected(single,e,w,p,c,m) == True{} : Bool}) ->
    Other(single,w,p,V.table(Pair.frame(w,p),t)):
  match single:
    case True{}: Unit{}
    case False{}:
      project(False{},w,p,t,m,ready,seal,Sym.accepted_reflection(Sym.squares(w),w,p,c,V.all(Pair.frame(w,p),m),first_ok,
        Proof.accept(e,True{},w,p,c,m,valid,ok),base))

def chosen(+ok: Bool, +s: B.Size, +a: Atlas.Checks, +single: Bool, +w: Nat, +p: M.Pairing, +c: Lower.Cache, +t: B.Page, +m: A.Snapshot,
    size: {s == B.Pair{} : B.Size}, +base: Lower.Good(c), +valid: Atlas.Good(w,a),
    +yes: {(checked(s,a,single,w,p,c,t,m) && Rows.all(Sym.squares(w),m)) && geometry(Sym.squares(w)) == ok : Bool}) ->
    Good(single,w,p,choose(ok,w,p,t)):
  match ok:
    case False{}: Unit{}
    case True{}:
      +sort = Index.ordered_pair(p)
      +x = examined(a,single,w,p,c,m)
      +y = sealed(s,t,m)
      +z = geometry(Sym.squares(w))
      +n = Sym.squares(w)
      +test = Rows.all(n,m)
      +checks = K.and_left((x && y) && test,z,yes)
      +geom = K.and_right((x && y) && test,z,yes)
      +both = K.and_left(x && y,test,checks)
      +ready = {(n,(Count.clocks_agree(n,64n,K.and_left(Nat.is_eq(n,64n),Board.checked(n),geom)),K.and_right(x && y,test,checks))) : Rows.Verified(m)}
      +seal = same(s,Pair.frame(w,p),t,m,size,K.and_right(x,y,both))
      +eq = K.and_left(x,y,both)
      +l = Proof.result(first(a,p),False{},w,p,c,m)
      +r = reflected(single,second(a,p),w,p,c,m)
      +one = white(first(a,p),w,p,c,m,Atlas.selected(w,a,False{},sort,valid),K.and_left(l,r,eq),geom)
      (project(True{},w,p,t,m,ready,seal,Sym.accepted(Sym.squares(w),w,p,True{},c,V.all(Pair.frame(w,p),m),one,base)),
       black(single,second(a,p),w,p,c,t,m,base,Atlas.selected(w,a,True{},sort,valid),ready,seal,one,K.and_right(l,r,eq)))

def packed(+s: B.Size, +a: Atlas.Checks, +single: Bool, +w: Nat, +p: M.Pairing, +d: Nat, +c: Lower.Cache, +t: B.Page, -x: Array<U32>,
    size: {s == B.Pair{} : B.Size}, base: Lower.Good(c), valid: Atlas.Good(w,a), saved: A.Saved(x)) ->
    Good(single,w,p,pack(geometry(Sym.squares(w)),s,a,single,w,p,Moves.table(d),c,t,x)):
  (+m,eq) = saved
  +book = Moves.table(d)
  +ok = checked(s,a,single,w,p,c,t,m)
  %Equal.sym(Array<U32>,x,A.restore(m),eq) : Good(single,w,p,pack(geometry(Sym.squares(w)),s,a,single,w,p,book,c,t,_))
  +n = Sym.squares(w)
  +test = Rows.all(n,m)
  %Equal.sym(S.Test,audit(s,a,single,w,p,book,c,t,A.restore(m)),(A.restore(m),ok),audited(s,a,single,w,p,d,c,t,m)) :
    Good(single,w,p,finish(geometry(n),w,p,t,Rows.outer(n,n,S.left(_))))
  %Equal.sym(S.Test,Rows.outer(n,n,(A.restore(m),Some{ok})),(A.restore(m),ok && test),Rows.inspected(n,n,m,Some{ok})) :
    Good(single,w,p,finish(geometry(n),w,p,t,_))
  chosen((ok && test) && geometry(n),s,a,single,w,p,c,t,m,size,base,valid,{==})

def assembled(+s: B.Size, +a: Atlas.Checks, +single: Bool, +w: Nat, +p: M.Pairing, +d: Nat, +c: Lower.Cache, r: Array<U32> & B.Page,
    size: {s == B.Pair{} : B.Size}, base: Lower.Good(c), valid: Atlas.Good(w,a)) ->
    Good(single,w,p,assemble(geometry(Sym.squares(w)),s,a,single,w,p,Moves.table(d),c,r)):
  (x,+t) = r
  packed(s,a,single,w,p,d,c,t,x,size,base,valid,A.image(x))

def made(+full: Bool, +a: Atlas.Checks, +single: Bool, +w: Nat, +p: M.Pairing, +c: Lower.Cache, +d: Nat,
    solve: @+x:M.Pairing -> @+y:Lower.Cache -> @+z:Moves.Table -> Array<U32> & B.Page, base: Lower.Good(c), valid: Atlas.Good(w,a)) ->
    Good(single,w,p,make(full,a,single,w,p,c,prepare(w,d),solve)):
  match full:
    case False{}: Unit{}
    case True{}: assembled(B.Pair{},a,single,w,p,d,c,solve(p,c,Moves.table(d)),{==},base,valid)

def generated(+a: Atlas.Checks, +single: Bool, +w: Nat, +p: M.Pairing, +c: Lower.Cache, base: Lower.Good(c), valid: Atlas.Good(w,a)) ->
    Good(single,w,p,generate(a,single,w,p,c)):
  made(Nat.is_eq(w,25n),a,single,w,p,c,Nat.min(w,6n),propose,base,valid)
