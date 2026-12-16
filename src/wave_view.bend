import Base
import ./three_man_index.bend as Eq
import ./four_man_material.bend as M
import ./king_safety.bend as K
import ./wave_rows.bend as Rows
import ./small_address.bend as Short
import ./array_image.bend as A
import ./table_address.bend as Key
import ./wdl_trie.bend as T
import ../laws/laws.bend as L
import ./four_man_index.bend as I
import ./wave_map.bend as Path
import ./wave_page.bend as B
import ./wave_seal.bend as Seal
import ./graph_profiles.bend as Q
import ./clock_profile.bend as P
import ./profile_table.bend as Match

# A proposed solution has one label per representative. The checker reads
# quiet successors directly from the solver's array while it visits the
# graph. The equivalent profile trie below is only needed in the proof.
type Layout is Data:
  Layout{width: Nat, scheme: Path.Scheme}

def width(w: Layout) -> Nat:
  match w:
    case Layout{n,_}: n

def scheme(w: Layout) -> Path.Scheme:
  match w:
    case Layout{_,s}: s

def select(on: Bool, size: B.Size, m: A.Snapshot, j: U32) -> P.Profile:
  match on:
    case False{}: P.Drawn{}
    case True{}: Seal.value(size,m,j)

def value_at(+s: Path.Scheme, +m: A.Snapshot, +i: U32) -> P.Profile:
  select(Path.available(s,i),Path.size(s),m,Rows.location(s,m,i))

def value(w: Layout, m: A.Snapshot, k: Key.Key) -> P.Profile:
  value_at(scheme(w),m,Key.low(k))

def fetch(on: Bool, +k: U32, a: Array<U32>) -> Array<U32> & P.Profile:
  match on:
    case False{}: (a,P.Drawn{})
    case True{}:
      +r = U32.shrn(k,25n)
      Rows.query(k,r,U32.is_zero(r),a)

def fetched(+on: Bool, +k: U32, +m: A.Snapshot) ->
    {fetch(on,k,A.restore(m)) == (A.restore(m),select(on,B.Pair{},m,Rows.entry(m,k))) : Array<U32> & P.Profile}:
  match on:
    case False{}: {==}
    case True{}:
      +r = U32.shrn(k,25n)
      Rows.queried(k,r,U32.is_zero(r),m)

def get(+s: Path.Scheme, +i: U32, a: Array<U32>) -> Array<U32> & P.Profile:
  match s:
    case Path.Officers{+pair,n}:
      +raw = I.unpacked(n,i)
      +j = Path.representative(raw,I.ordered_pair(pair))
      fetch(Path.playable(pair,True{},raw),j,a)
    case _: B.lookup(Path.size(s),Path.location(s,i),a)

def got(+s: Path.Scheme, +m: A.Snapshot, +i: U32) ->
    {get(s,i,A.restore(m)) == (A.restore(m),value_at(s,m,i)) : Array<U32> & P.Profile}:
  match s:
    case Path.Officers{+pair,+n}: fetched(Path.available(s,i),Path.representative(I.unpacked(n,i),I.ordered_pair(pair)),m)
    case Path.Pawns{_}: Seal.lookup(Path.size(s),Path.location(s,i),m)
    case Path.RookPawn{_}: Seal.lookup(Path.size(s),Path.location(s,i),m)

def tree(n: Nat, +bit: Key.Key, +prefix: Key.Key, +w: Layout, +m: A.Snapshot) -> Q.Ranks:
  match n:
    case 0n: Q.Rank{value(w, m, prefix)}
    case 1n++d:
      +next = Key.double(bit)
      Q.join(tree(d, next, prefix, w, m), tree(d, next, Key.combine(prefix, bit), w, m))

def all(+w: Layout, m: A.Snapshot) -> Q.Ranks:
  tree(width(w), Key.one(), Key.zero(), w, m)

def merged(+h: Bool, +eq: Bool, +x: P.Profile, +y: P.Profile, yes: {Match.equal(x, y) == eq : Bool}) ->
    {Q.child(h, Q.merge(eq, x, y)) == Q.child(h, Q.Branch{Q.Rank{x}, Q.Rank{y}}) : Q.Ranks}:
  match h eq:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}:
      Equal.cong(P.Profile, Q.Ranks, p => Q.Rank{p}, x, y, Match.equal_sound(x, y, yes))

def joined(+h: Bool, +l: Q.Ranks, +r: Q.Ranks) ->
    {Q.child(h, Q.join(l, r)) == Q.child(h, Q.Branch{l, r}) : Q.Ranks}:
  match l r:
    case Q.Rank{+x} Q.Rank{+y}: merged(h, Match.equal(x, y), x, y, {==})
    case Q.Rank{_} Q.Branch{_, _}: {==}
    case Q.Rank{_} Q.Quad{_, _, _, _}: {==}
    case Q.Branch{_, _} _: {==}
    case Q.Quad{_, _, _, _} _: {==}

def subtree(+h: Bool, +d: Nat, +bit: Key.Key, +k: Key.Key, +w: Layout, +m: A.Snapshot) ->
    {Q.child(h, tree(1n+d, bit, k, w, m)) == tree(d, Key.double(bit), T.next_prefix(h, bit, k), w, m) : Q.Ranks}:
  match h:
    case False{}: joined(h, tree(d, Key.double(bit), k, w, m), tree(d, Key.double(bit), Key.combine(k, bit), w, m))
    case True{}: joined(h, tree(d, Key.double(bit), k, w, m), tree(d, Key.double(bit), Key.combine(k, bit), w, m))

def lookup(+n: Nat, +bit: Key.Key, +k: Key.Key, +w: Layout, +m: A.Snapshot, +j: U32) ->
    {Q.lookup(tree(n, bit, k, w, m), j) == value(w, m, T.address(n, bit, k, Key.small(j))) : P.Profile}:
  match n:
    case 0n: {==}
    case 1n++d:
      +t = tree(n, bit, k, w, m)
      +v = value(w, m, T.address(n, bit, k, Key.small(j)))
      +h = Q.bit(j)
      +p = Q.child(h, t)
      +a = Key.double(bit)
      +b = T.next_prefix(h, bit, k)
      %Equal.sym(P.Profile, Q.lookup(t, j), Q.lookup(p, U32.shr(j)), Q.next_lookup(j, h, t)) : {_ == v : P.Profile}
      %Equal.sym(Q.Ranks, p, tree(d, a, b, w, m), subtree(h, d, bit, k, w, m)) : {Q.lookup(_, U32.shr(j)) == v : P.Profile}
      lookup(d, a, b, w, m, U32.shr(j))

def address(w: Layout, j: U32) -> Key.Key:
  Short.address(width(w), j)

def read(+w: Layout, j: U32, a: Array<U32>) -> Array<U32> & P.Profile:
  get(scheme(w),Key.low(address(w,j)),a)

def read_exact(+w: Layout, +j: U32, +m: A.Snapshot) ->
    {read(w, j, A.restore(m)) == (A.restore(m), Q.lookup(all(w, m), j)) : Array<U32> & P.Profile}:
  +k = T.address(width(w), Key.one(), Key.zero(), Key.small(j))
  %Equal.sym(P.Profile, Q.lookup(all(w, m), j), value(w, m, k), lookup(width(w), Key.one(), Key.zero(), w, m, j)) :
    {read(w, j, A.restore(m)) == (A.restore(m), _) : Array<U32> & P.Profile}
  %Short.exact(width(w), j) : {read(w, j, A.restore(m)) == (A.restore(m), value(w, m, _)) : Array<U32> & P.Profile}
  got(scheme(w),m,Key.low(address(w,j)))

def State() -> Type: Array<U32> & P.Profile

def advance(row: State, acc: P.Profile) -> State:
  (a, p) = row
  (a, P.better(acc, P.quiet(p)))

# Specialize the read loop once per group of quiet replies. No
# assumptions about a layout are needed outside these three cases.
def Reader() -> Type: @+w:Layout -> U32 -> Array<U32> -> State

def Plan() -> Type: @+w:Layout -> Layout

def Reads(~pull: Reader(), ~plan: Plan()) -> Type:
  @+w:Layout -> @+j:U32 -> @+m:A.Snapshot -> {pull(w,j,A.restore(m)) == read(plan(w),j,A.restore(m)) : State}

def pawn(~kind: B.Size, ~n: Nat, +w: Layout, j: U32, a: Array<U32>) -> State:
  B.lookup(kind,Path.pawns(kind,Key.low(Short.address(n,j))),a)

def slice(~kind: B.Size, ~n: Nat, +w: Layout) -> Layout:
  match w:
    case Layout{_,_}: Layout{n,Path.Pawns{kind}}

def sliced(~kind: B.Size, ~n: Nat, +w: Layout, +j: U32, +m: A.Snapshot) ->
    {pawn(~kind,~n,w,j,A.restore(m)) == read(slice(~kind,~n,w),j,A.restore(m)) : State}:
  match w:
    case Layout{_,_}: {==}

def officers(+w: Layout, j: U32, a: Array<U32>) -> State:
  match w:
    case Layout{_,Path.Officers{+pair,_}}:
      +raw = I.unpacked(25n,U32.and(33554431,j))
      +k = Path.representative(raw,I.ordered_pair(pair))
      fetch(Path.playable(pair,True{},raw),k,a)
    case _: read(w,j,a)

def pair(+w: Layout) -> Layout:
  match w:
    case Layout{_,Path.Officers{p,_}}: Layout{25n,Path.Officers{p,25n}}
    case _: w

def paired(+w: Layout, +j: U32, +m: A.Snapshot) ->
    {officers(w,j,A.restore(m)) == read(pair(w),j,A.restore(m)) : State}:
  match w:
    case Layout{_,Path.Officers{_,_}}: {==}
    case Layout{_,Path.Pawns{_}}: {==}
    case Layout{_,Path.RookPawn{_}}: {==}

def Fits(on: Bool, x: Layout, y: Layout) -> Data:
  match on:
    case False{}: Unit
    case True{}: {x == y : Layout}

def fit(+on: Bool, +s: Path.Scheme, +d: Nat, +n: Nat, yes: {Nat.is_eq(d,n) == on : Bool}) ->
    Fits(on,Layout{d,s},Layout{n,s}):
  match on:
    case False{}: Unit{}
    case True{}: Equal.cong(Nat,Layout,j => Layout{j,s},d,n,Eq.clocks_agree(d,n,yes))

def shared(+on: Bool, +p: M.Pairing, +n: Nat, +v: Nat, +yes: {Nat.is_eq(25n,n) && Nat.is_eq(25n,v) == on : Bool}) ->
    Fits(on,Layout{25n,Path.Officers{p,25n}},Layout{n,Path.Officers{p,v}}):
  match on:
    case False{}: Unit{}
    case True{}:
      %Eq.clocks_agree(25n,n,K.and_left(Nat.is_eq(25n,n),Nat.is_eq(25n,v),yes)) :
        {Layout{25n,Path.Officers{p,25n}} == Layout{_,Path.Officers{p,v}} : Layout}
      %Eq.clocks_agree(25n,v,K.and_right(Nat.is_eq(25n,n),Nat.is_eq(25n,v),yes)) :
        {Layout{25n,Path.Officers{p,25n}} == Layout{25n,Path.Officers{p,_}} : Layout}
      {==}

def push(~pull: Reader(), w: Layout, j: U32, a: Array<U32>, acc: P.Profile) -> State:
  match acc:
    case P.WinIn{0n}: (a, acc)
    case P.WinIn{1n}: (a, acc)
    case _: advance(pull(w, j, a), acc)

def add(~pull: Reader(), w: Layout, j: U32, state: State) -> State:
  (a, p) = state
  push(~pull,w, j, a, p)

def advanced(~pull: Reader(), ~plan: Plan(), ~exact: Reads(~pull,~plan), +w: Layout, +j: U32, +m: A.Snapshot, +p: P.Profile) ->
    {advance(pull(w, j, A.restore(m)), p) == (A.restore(m), Q.add(all(plan(w), m), j, p)) : State}:
  +t = all(plan(w), m)
  %Q.added(t, j, p) : {advance(pull(w, j, A.restore(m)), p) == (A.restore(m), _) : State}
  Equal.cong(State, State, v => advance(v, p), pull(w, j, A.restore(m)), (A.restore(m), Q.lookup(t, j)), Equal.trans(State,pull(w,j,A.restore(m)),read(plan(w),j,A.restore(m)),(A.restore(m),Q.lookup(t,j)),exact(w,j,m),read_exact(plan(w),j,m)))

def pushed(~pull: Reader(), ~plan: Plan(), ~exact: Reads(~pull,~plan), +w: Layout, +j: U32, +m: A.Snapshot, +p: P.Profile) ->
    {push(~pull,w, j, A.restore(m), p) == (A.restore(m), Q.add(all(plan(w), m), j, p)) : State}:
  match p:
    case P.WinIn{0n}: {==}
    case P.WinIn{1n}: {==}
    case P.WinIn{2n+_}: advanced(~pull,~plan,~exact,w, j, m, p)
    case P.LossIn{_}: advanced(~pull,~plan,~exact,w, j, m, p)
    case P.Drawn{}: advanced(~pull,~plan,~exact,w, j, m, p)

def added(~pull: Reader(), ~plan: Plan(), ~exact: Reads(~pull,~plan), +w: Layout, +j: U32, +m: A.Snapshot, +p: P.Profile, -v: State, eq: {v == (A.restore(m), p) : State}) ->
    {add(~pull,w, j, v) == (A.restore(m), Q.add(all(plan(w), m), j, p)) : State}:
  %Equal.sym(State, v, (A.restore(m), p), eq) : {add(~pull,w, j, _) == (A.restore(m), Q.add(all(plan(w), m), j, p)) : State}
  pushed(~pull,~plan,~exact,w, j, m, p)

def fixed(v: P.Profile, state: State) -> State:
  (a, p) = state
  (a, P.better(p, v))

def compare(ok: Bool, expected: P.Profile, state: State) -> Array<U32> & Bool:
  (a, p) = state
  (a, ok && Match.equal(expected, p))

def drawn(p: P.Profile) -> Bool:
  match p:
    case P.Drawn{}: True{}
    case _: False{}

# Projecting the erased profile tree and reading the packed scores
# agree at every address, including the padding outside playable states.
def point(+later: Bool, +on: Bool, +size: B.Size, +t: B.Page, +m: A.Snapshot, +i: U32, ok: Seal.Good(size,t,m)) ->
    {Path.read(on,size,t,i) == P.value(Seal.budget(later),select(on,size,m,i)) : L.WDL}:
  match on:
    case False{}: {==}
    case True{}: Seal.certified(later,size,t,m,i,ok)

def side(+later: Bool, -score: @+k:Key.Key -> L.WDL, +d: Nat, +bit: Key.Key, +k: Key.Key, +w: Layout, +m: A.Snapshot, +h: Bool,
    good: T.Good(score,1n+d,bit,k,Q.project(Seal.budget(later),tree(1n+d,bit,k,w,m)))) ->
    T.Good(score,d,Key.double(bit),T.next_prefix(h,bit,k),Q.project(Seal.budget(later),tree(d,Key.double(bit),T.next_prefix(h,bit,k),w,m))):
  +q = tree(1n+d,bit,k,w,m)
  +b = Key.double(bit)
  +j = T.next_prefix(h,bit,k)
  %subtree(h,d,bit,k,w,m) : T.Good(score,d,b,j,Q.project(Seal.budget(later),_))
  %Q.projected_child(Seal.budget(later),h,q) : T.Good(score,d,b,j,_)
  T.select_good(score,d,bit,k,Q.project(Seal.budget(later),q),h,good)

def projected(+later: Bool, +s: Path.Scheme, +i: U32, +t: B.Page, +m: A.Snapshot,
    ready: Rows.Correct(s,m), ok: Seal.Good(Path.size(s),t,m)) ->
    {Path.score(s,t,i) == P.value(Seal.budget(later),value_at(s,m,i)) : L.WDL}:
  %Equal.sym(U32,Rows.location(s,m,i),Path.location(s,i),Rows.located(s,m,i,ready)) :
    {Path.score(s,t,i) == P.value(Seal.budget(later),select(Path.available(s,i),Path.size(s),m,_)) : L.WDL}
  point(later,Path.available(s,i),Path.size(s),t,m,Path.location(s,i),ok)

def transfer(+later: Bool, -score: @+k:Key.Key -> L.WDL, +n: Nat, +bit: Key.Key, +k: Key.Key,
    +w: Layout, +t: B.Page, +m: A.Snapshot, +ready: Rows.Correct(scheme(w),m), +ok: Seal.Good(Path.size(scheme(w)),t,m),
    +good: T.Good(score,n,bit,k,Q.project(Seal.budget(later),tree(n,bit,k,w,m)))) ->
    T.Good(score,n,bit,k,T.plane(n,bit,k,scheme(w),t)):
  match n:
    case 0n:
      +s = scheme(w)
      +i = Key.low(k)
      %Equal.sym(L.WDL,Path.score(s,t,i),P.value(Seal.budget(later),value(w,m,k)),
        projected(later,s,i,t,m,ready,ok)) :
        {T.Uniform{_} == T.Uniform{score(k)} : T.Table}
      good
    case 1n++d:
      +b = Key.double(bit)
      (transfer(later,score,d,b,k,w,t,m,ready,ok,side(later,score,d,bit,k,w,m,False{},good)),
       transfer(later,score,d,b,Key.combine(k,bit),w,t,m,ready,ok,side(later,score,d,bit,k,w,m,True{},good)))

def table(+w: Layout, t: B.Page) -> T.Table:
  T.plane(width(w),Key.one(),Key.zero(),scheme(w),t)

def at_clock(+later: Bool, -score: @+k:Key.Key -> L.WDL, +w: Layout, +t: B.Page, +m: A.Snapshot,
    ready: Rows.Correct(scheme(w),m), ok: Seal.Good(Path.size(scheme(w)),t,m),
    good: T.Good(score,width(w),Key.one(),Key.zero(),Q.project(Seal.budget(later),all(w,m)))) ->
    T.Good(score,width(w),Key.one(),Key.zero(),table(w,t)):
  transfer(later,score,width(w),Key.one(),Key.zero(),w,t,m,ready,ok,good)


def valid(-score: @+k:Key.Key -> L.WDL, +w: Layout, +t: B.Page, +m: A.Snapshot,
    ready: Rows.Correct(scheme(w),m), ok: Seal.Good(Path.size(scheme(w)),t,m),
    good: T.Good(score,width(w),Key.one(),Key.zero(),Q.project(100n,all(w,m)))) ->
    T.Good(score,width(w),Key.one(),Key.zero(),table(w,t)):
  at_clock(False{},score,w,t,m,ready,ok,good)
