import Base
import ./wave_rows.bend as Rows
import ./array_image.bend as A
import ./pawn_cache.bend as B
import ./pawn_index.bend as I
import ./pawn_reflection.bend as R
import ./move_targets.bend as Moves
import ./paired_pawn_slices.bend as Pair
import ./table_address.bend as Key
import ./table_layout.bend as Plane
import ./wave_page.bend as Page
import ./wave_map.bend as Path
import ./wave_view.bend as V
import ./wave_seal.bend as S
import ./wave_pawn.bend as P
import ./wave_pawn_check.bend as C
import ./wave_pawn_reflection.bend as F
import ./wave_pawn_store.bend as Store
import ./king_safety.bend as K
import ./graph_profiles.bend as Q
import ./pawn_profiles.bend as Profiles

# All four orientations use the same label array. Read it linearly
# through the equation checks and the audit of the final packed page.
type Task is Data:
  Origin{w: V.Layout, s: Plane.Layout}
  Mirror{w: V.Layout, p: R.Reflection}
  Pack{size: Page.Size, t: Page.Page}
  Confirm{ok: Bool}

def test(task: Task, book: Moves.Table, c: B.Stock, a: Array<U32>) -> S.Test:
  match task:
    case Origin{w,s}: C.check(w,book,s,c,a)
    case Mirror{w,p}: F.check(p,w,book,c,a)
    case Pack{size,t}: S.audit(size,t,a)
    case Confirm{ok}: (a,ok)

def examined(task: Task, book: Moves.Table, c: B.Stock, m: A.Snapshot) -> Bool:
  match task:
    case Origin{w,s}: C.result(w,book,s,c,m)
    case Mirror{w,p}: F.result(p,w,book,c,m)
    case Pack{+size,t}: S.checked(Page.depth(size),Key.one(),Key.zero(),size,t,m)
    case Confirm{ok}: ok

def tested(+task: Task, +book: Moves.Table, +c: B.Stock, +m: A.Snapshot) ->
    {test(task,book,c,A.restore(m)) == (A.restore(m),examined(task,book,c,m)) : S.Test}:
  match task:
    case Origin{+w,+s}: C.walked(V.width(w),Key.one(),Key.zero(),C.Job{w,book,s,c},m,None{})
    case Mirror{+w,+p}: F.inspected(p,w,book,c,m)
    case Pack{+size,+t}: S.audited(size,t,m)
    case Confirm{_}: {==}

def before(r: S.Test, ok: Bool) -> S.Test:
  (a,yes) = r
  (a,yes && ok)

def next(task: Task, book: Moves.Table, c: B.Stock, r: S.Test) -> S.Test:
  (a,ok) = r
  before(test(task,book,c,a),ok)

def run(tasks: List<&2,Task>, +book: Moves.Table, +c: B.Stock, a: Array<U32>) -> S.Test:
  match tasks:
    case Nil{}: (a,True{})
    case t <> rest: next(t,book,c,run(rest,book,c,a))

def checked(tasks: List<&2,Task>, +book: Moves.Table, +c: B.Stock, +m: A.Snapshot) -> Bool:
  match tasks:
    case Nil{}: True{}
    case t <> rest: examined(t,book,c,m) && checked(rest,book,c,m)

def audited(+tasks: List<&2,Task>, +book: Moves.Table, +c: B.Stock, +m: A.Snapshot) ->
    {run(tasks,book,c,A.restore(m)) == (A.restore(m),checked(tasks,book,c,m)) : S.Test}:
  match tasks:
    case Nil{}: {==}
    case +t <> +rest:
      +tail = checked(rest,book,c,m)
      +yes = examined(t,book,c,m)
      %Equal.sym(S.Test,run(rest,book,c,A.restore(m)),(A.restore(m),tail),audited(rest,book,c,m)) :
        {next(t,book,c,_) == (A.restore(m),yes && tail) : S.Test}
      Equal.cong(S.Test,S.Test,r => before(r,tail),test(t,book,c,A.restore(m)),(A.restore(m),yes),tested(t,book,c,m))

def alignment(castle: Bool, d: Nat) -> Bool:
  match castle:
    case False{}: True{}
    case True{}: F.linked(d,False{},Key.one(),Key.zero())

def extra(also: Bool, +castle: Bool, +s: I.Layout, other: I.Layout, +w: V.Layout) -> List<&2,Task>:
  match also:
    case False{}: []
    case True{}: [Mirror{w,Store.file(castle,s)},Mirror{w,Store.both(castle,s,other)},Confirm{alignment(castle,V.width(w))}]

def plan(also: Bool, +castle: Bool, +s: I.Layout, +other: I.Layout, +d: Nat, +size: Page.Size, t: Page.Page) -> List<&2,Task>:
  +p = Pair.pair(castle,s,other)
  +v = P.frame(castle,False{},d,size)
  w = P.frame(castle,True{},d,size)
  Pack{Path.size(V.scheme(v)),t} <> Origin{v,R.source(p)} <> Mirror{v,p} <> extra(also,castle,s,other,w)


def linked(+f: U32, +r: Bool, +castle: Bool, +s: I.Layout, +u: I.Layout, +d: Nat, +size: Page.Size, +m: A.Snapshot,
    ok: {alignment(castle,d) == True{} : Bool}) ->
    R.Shared(R.Reflection{f,r,castle,s,u},d,V.all(P.frame(castle,False{},d,size),m),V.all(P.frame(castle,True{},d,size),m)):
  match castle:
    case False{}: {==}
    case True{}: F.related(d,False{},Key.one(),Key.zero(),d,m,ok)

def same_size(+castle: Bool, +size: Page.Size) ->
    {Path.size(P.scheme(castle,False{},size)) == Path.size(P.scheme(castle,True{},size)) : Page.Size}:
  match castle:
    case False{}: {==}
    case True{}: {==}

def sealed(+castle: Bool, +size: Page.Size, +t: Page.Page, +m: A.Snapshot,
    ok: S.Good(Path.size(P.scheme(castle,False{},size)),t,m)) ->
    S.Good(Path.size(P.scheme(castle,True{},size)),t,m):
  %same_size(castle,size) : S.Good(_,t,m)
  ok

def plain(+castle: Bool, +other: Bool, +size: Page.Size, +m: A.Snapshot) ->
    Rows.Correct(P.scheme(castle,other,size),m):
  match castle:
    case True{}: Unit{}
    case False{}: Unit{}

def root(+w: V.Layout, +s: Plane.Layout, +c: B.Stock, +t: Page.Page, +m: A.Snapshot,
    +sound: B.Sound(c), +ready: Rows.Correct(V.scheme(w),m), +seal: S.Good(Path.size(V.scheme(w)),t,m),
    +ok: {Profiles.check(V.all(w,m),R.graph(V.all(w,m),V.width(w),s,c),V.all(w,m)) == True{} : Bool}) ->
    Store.Scores(V.width(w),s,V.table(w,t)):
  (V.valid(B.slot(s,64,0n),w,t,m,ready,seal,R.original(100n,0n,V.width(w),s,c,V.all(w,m),{==},ok,sound)),
   V.at_clock(True{},B.slot(s,64,1n),w,t,m,ready,seal,R.original(99n,1n,V.width(w),s,c,V.all(w,m),{==},ok,sound)))

def mirror(+p: R.Reflection, +w: V.Layout, +book: Moves.Table, +c: B.Stock, +t: Page.Page, +m: A.Snapshot, +x: Q.Ranks,
    +cert: R.Certified(p), +valid: Moves.Good(64n,book), +sound: B.Sound(c), +ready: Rows.Correct(V.scheme(w),m), +seal: S.Good(Path.size(V.scheme(w)),t,m),
    +link: R.Shared(p,V.width(w),x,V.all(w,m)),
    +base: {Profiles.check(x,R.graph(x,V.width(w),R.source(p),c),x) == True{} : Bool},
    +ok: {F.result(p,w,book,c,m) == True{} : Bool}) ->
    Store.Scores(V.width(w),R.target(p),V.table(w,t)):
  (V.valid(B.slot(R.target(p),64,0n),w,t,m,ready,seal,
    R.valid(100n,0n,p,V.width(w),c,x,V.all(w,m),cert,link,{==},base,F.accepted(p,w,book,c,m,valid,ok),sound)),
   V.at_clock(True{},B.slot(R.target(p),64,1n),w,t,m,ready,seal,
    R.valid(99n,1n,p,V.width(w),c,x,V.all(w,m),cert,link,{==},base,F.accepted(p,w,book,c,m,valid,ok),sound)))

def other_files(+also: Bool, +castle: Bool, +s: I.Layout, +other: I.Layout, +d: Nat, +size: Page.Size,
    +book: Moves.Table, +c: B.Stock, +t: Page.Page, +m: A.Snapshot, cert: Pair.Files(), +valid: Moves.Good(64n,book), +sound: B.Sound(c),
    +seal: S.Good(Path.size(P.scheme(castle,True{},size)),t,m),
    +base: {Profiles.check(V.all(P.frame(castle,False{},d,size),m),R.graph(V.all(P.frame(castle,False{},d,size),m),d,R.source(Pair.pair(castle,s,other)),c),V.all(P.frame(castle,False{},d,size),m)) == True{} : Bool},
    +ok: {checked(extra(also,castle,s,other,P.frame(castle,True{},d,size)),book,c,m) == True{} : Bool}) ->
    Store.Extra(also,d,castle,s,other,V.table(P.frame(castle,True{},d,size),t)):
  match also:
    case False{}: Unit{}
    case True{}:
      (ca,cb) = cert
      +w = P.frame(castle,True{},d,size)
      +x = V.all(P.frame(castle,False{},d,size),m)
      +a = Store.file(castle,s)
      +b = Store.both(castle,s,other)
      +l = F.result(a,w,book,c,m)
      +r = F.result(b,w,book,c,m)
      +z = alignment(castle,d)
      +tails = K.and_right(l,r && (z && True{}),ok)
      +both = K.and_left(z,True{},K.and_right(r,z && True{},tails))
      (mirror(a,w,book,c,t,m,x,ca,valid,sound,plain(castle,True{},size,m),seal,linked(1,False{},castle,s,I.across(s),d,size,m,both),base,K.and_left(l,r && (z && True{}),ok)),
       mirror(b,w,book,c,t,m,x,cb,valid,sound,plain(castle,True{},size,m),seal,linked(3,True{},castle,s,I.across(other),d,size,m,both),base,K.and_left(r,z && True{},tails)))

def accepted(+also: Bool, +castle: Bool, +s: I.Layout, +other: I.Layout, +d: Nat, +size: Page.Size,
    +book: Moves.Table, +c: B.Stock, +t: Page.Page, +m: A.Snapshot, cert: Pair.Maps(), +valid: Moves.Good(64n,book), +sound: B.Sound(c),
    +ok: {checked(plan(also,castle,s,other,d,size,t),book,c,m) == True{} : Bool}) ->
    Store.Valid(also,d,castle,s,other,V.table(P.frame(castle,False{},d,size),t),V.table(P.frame(castle,True{},d,size),t)):
  (colors,files) = cert
  +p = Pair.pair(castle,s,other)
  +v = P.frame(castle,False{},d,size)
  +w = P.frame(castle,True{},d,size)
  +x = V.all(v,m)
  +z = Path.size(V.scheme(v))
  +l = R.source(p)
  +a = S.checked(Page.depth(z),Key.one(),Key.zero(),z,t,m)
  +b = C.result(v,book,l,c,m)
  +y = F.result(p,v,book,c,m)
  +e = checked(extra(also,castle,s,other,w),book,c,m)
  +seal = K.and_left(a,b && (y && e),ok)
  +r = K.and_right(a,b && (y && e),ok)
  +base = C.accepted(v,book,l,c,m,valid,K.and_left(b,y && e,r))
  +copies = K.and_right(b,y && e,r)
  ((root(v,l,c,t,m,sound,plain(castle,False{},size,m),seal,base),mirror(p,v,book,c,t,m,x,colors,valid,sound,plain(castle,False{},size,m),seal,R.shared(p,d,x),base,K.and_left(y,e,copies))),
   other_files(also,castle,s,other,d,size,book,c,t,m,files,valid,sound,sealed(castle,size,t,m,seal),base,K.and_right(y,e,copies)))

def tasks(also: Bool, +castle: Bool, s: I.Layout, other: Maybe<&2,I.Layout>, d: Nat, size: Page.Size, t: Page.Page) -> List<&2,Task>:
  match other:
    case Some{p}: plan(also,castle,s,p,d,size,t)
    case None{}:
      +v = P.frame(castle,False{},d,size)
      [Pack{Path.size(V.scheme(v)),t},Origin{v,Plane.Layout{castle,Plane.FixedPawns{s}}}]

def verified(+also: Bool, +castle: Bool, +s: I.Layout, +other: Maybe<&2,I.Layout>, +d: Nat, +size: Page.Size,
    +book: Moves.Table, +c: B.Stock, +t: Page.Page, +m: A.Snapshot, cert: Pair.Maps(), +valid: Moves.Good(64n,book), +sound: B.Sound(c),
    +ok: {checked(tasks(also,castle,s,other,d,size,t),book,c,m) == True{} : Bool}) ->
    Store.Placed(also,d,castle,s,other,V.table(P.frame(castle,False{},d,size),t),V.table(P.frame(castle,True{},d,size),t)):
  match other:
    case Some{+p}: accepted(also,castle,s,p,d,size,book,c,t,m,cert,valid,sound,ok)
    case None{}:
      +v = P.frame(castle,False{},d,size)
      +l = {Plane.Layout{castle,Plane.FixedPawns{s}} : Plane.Layout}
      +z = Path.size(V.scheme(v))
      +a = S.checked(Page.depth(z),Key.one(),Key.zero(),z,t,m)
      +b = C.result(v,book,l,c,m)
      root(v,l,c,t,m,sound,plain(castle,False{},size,m),K.and_left(a,b && True{},ok),C.accepted(v,book,l,c,m,valid,K.and_left(b,True{},K.and_right(a,b && True{},ok))))
