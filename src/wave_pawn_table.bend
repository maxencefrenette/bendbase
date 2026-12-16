import Base
import ./wave_pack.bend as Pack
import ./array_image.bend as A
import ./pawn_cache.bend as B
import ./pawn_index.bend as I
import ./move_targets.bend as Moves
import ./paired_pawn_slices.bend as Pair
import ./wave_page.bend as Page
import ./wave_map.bend as Path
import ./wave_view.bend as V
import ./wave_seal.bend as S
import ./wave_pawn.bend as P
import ./wave_pawn_store.bend as Store
import ./wave_pawn_audit.bend as Audit

# Failure to certify an optimization always selects the general generator.
def choose(ok: Bool, also: Bool, +castle: Bool, s: I.Layout, other: Maybe<&2,I.Layout>, +d: Nat, +size: Page.Size,
    +t: Page.Page, c: B.Stock, b: B.Book) -> Maybe<&2,B.Book>:
  match ok:
    case False{}: None{}
    case True{}:
      l = V.table(P.frame(castle,False{},d,size),t)
      r = V.table(P.frame(castle,True{},d,size),t)
      Some{Store.place(also,d,castle,s,other,l,r,c,b)}

def finish(also: Bool, castle: Bool, s: I.Layout, other: Maybe<&2,I.Layout>, d: Nat, size: Page.Size, t: Page.Page,
    c: B.Stock, b: B.Book, r: S.Test) -> Maybe<&2,B.Book>:
  (_,ok) = r
  choose(ok,also,castle,s,other,d,size,t,c,b)

def pack(+also: Bool, +castle: Bool, +s: I.Layout, +other: Maybe<&2,I.Layout>, +d: Nat, +size: Page.Size, moves: Moves.Table,
    +c: B.Stock, b: B.Book, +t: Page.Page, a: Array<U32>) -> Maybe<&2,B.Book>:
  checks = Audit.tasks(also,castle,s,other,d,size,t)
  finish(also,castle,s,other,d,size,t,c,b,Audit.run(checks,moves,c,a))

def assemble(also: Bool, castle: Bool, s: I.Layout, other: Maybe<&2,I.Layout>, d: Nat, size: Page.Size, moves: Moves.Table,
    c: B.Stock, b: B.Book, r: Array<U32> & Page.Page) -> Maybe<&2,B.Book>:
  (a,t) = r
  pack(also,castle,s,other,d,size,moves,c,b,t,a)

def propose(+castle: Bool, +s: I.Layout, +moves: Moves.Table, +c: B.Stock) -> Array<U32> & Page.Page:
  Pack.build(Path.size(P.scheme(castle,False{},P.size(s))),P.layout(P.canonical(s)),P.labels(castle,s,c,moves))

def Solver() -> Type:
  @+castle:Bool -> @+s:I.Layout -> @+moves:Moves.Table -> @+c:B.Stock -> Array<U32> & Page.Page

def make(on: Bool, also: Bool, +castle: Bool, +s: I.Layout, other: Maybe<&2,I.Layout>, d: Nat, +moves: Moves.Table,
    +c: B.Stock, b: B.Book, solve: Solver) -> Maybe<&2,B.Book>:
  match on:
    case False{}: None{}
    case True{}: assemble(also,castle,s,other,d,P.size(s),moves,c,b,solve(castle,s,moves,c))

def eligible(+n: Nat) -> Bool: Nat.is_eq(n,13n) || Nat.is_eq(n,19n)

def try_page(+also: Bool, +castle: Bool, +s: I.Layout, +other: Maybe<&2,I.Layout>, +d: Nat, moves: Moves.Table, c: B.Stock,
    b: B.Book) -> Maybe<&2,B.Book>:
  make(eligible(d),also,castle,s,other,d,moves,c,b,propose)

def Good(r: Maybe<&2,B.Book>) -> Data:
  match r:
    case None{}: Unit
    case Some{b}: B.Good(b)

def chosen(+ok: Bool, +also: Bool, +castle: Bool, +s: I.Layout, +other: Maybe<&2,I.Layout>, +d: Nat, +size: Page.Size,
    +moves: Moves.Table, +c: B.Stock, +b: B.Book, +t: Page.Page, +m: A.Snapshot, cert: Pair.Maps(), valid: Moves.Good(64n,moves),
    +sound: B.Sound(c), good: B.Good(b),
    yes: {Audit.checked(Audit.tasks(also,castle,s,other,d,size,t),moves,c,m) == ok : Bool}) ->
    Good(choose(ok,also,castle,s,other,d,size,t,c,b)):
  match ok:
    case False{}: Unit{}
    case True{}:
      +l = V.table(P.frame(castle,False{},d,size),t)
      +r = V.table(P.frame(castle,True{},d,size),t)
      Store.placed(also,d,castle,s,other,l,r,c,b,sound,
        Audit.verified(also,castle,s,other,d,size,moves,c,t,m,cert,valid,sound,yes),good)

def packed(+also: Bool, +castle: Bool, +s: I.Layout, +other: Maybe<&2,I.Layout>, +d: Nat, +size: Page.Size,
    +moves: Moves.Table, +c: B.Stock, +b: B.Book, +t: Page.Page, -a: Array<U32>, cert: Pair.Maps(), valid: Moves.Good(64n,moves),
    sound: B.Sound(c), good: B.Good(b), saved: A.Saved(a)) ->
    Good(pack(also,castle,s,other,d,size,moves,c,b,t,a)):
  (+m,eq) = saved
  +tasks = Audit.tasks(also,castle,s,other,d,size,t)
  +ok = Audit.checked(tasks,moves,c,m)
  %Equal.sym(Array<U32>,a,A.restore(m),eq) : Good(pack(also,castle,s,other,d,size,moves,c,b,t,_))
  %Equal.sym(S.Test,Audit.run(tasks,moves,c,A.restore(m)),(A.restore(m),ok),Audit.audited(tasks,moves,c,m)) :
    Good(finish(also,castle,s,other,d,size,t,c,b,_))
  chosen(ok,also,castle,s,other,d,size,moves,c,b,t,m,cert,valid,sound,good,{==})

def assembled(+also: Bool, +castle: Bool, +s: I.Layout, +other: Maybe<&2,I.Layout>, +d: Nat, +size: Page.Size,
    +moves: Moves.Table, +c: B.Stock, +b: B.Book, r: Array<U32> & Page.Page, cert: Pair.Maps(), valid: Moves.Good(64n,moves),
    sound: B.Sound(c), good: B.Good(b)) ->
    Good(assemble(also,castle,s,other,d,size,moves,c,b,r)):
  (a,+t) = r
  packed(also,castle,s,other,d,size,moves,c,b,t,a,cert,valid,sound,good,A.image(a))

def made(+on: Bool, +also: Bool, +castle: Bool, +s: I.Layout, +other: Maybe<&2,I.Layout>, +d: Nat,
    +moves: Moves.Table, +c: B.Stock, +b: B.Book, solve: Solver, cert: Pair.Maps(), valid: Moves.Good(64n,moves),
    sound: B.Sound(c), good: B.Good(b)) ->
    Good(make(on,also,castle,s,other,d,moves,c,b,solve)):
  match on:
    case False{}: Unit{}
    case True{}: assembled(also,castle,s,other,d,P.size(s),moves,c,b,solve(castle,s,moves,c),cert,valid,sound,good)

def fallback(r: Maybe<&2,B.Book>, also: Bool, d: Nat, castle: Bool, s: I.Layout, other: I.Layout,
    c: B.Stock, b: B.Book) -> B.Book:
  match r:
    case Some{x}: x
    case None{}: Pair.generate(also,d,castle,s,other,c,b)

def fallback_good(+r: Maybe<&2,B.Book>, +also: Bool, +d: Nat, +castle: Bool, +s: I.Layout, +other: I.Layout,
    +c: B.Stock, +b: B.Book, sound: B.Sound(c), good: B.Good(b), yes: Good(r)) ->
    B.Good(fallback(r,also,d,castle,s,other,c,b)):
  match r:
    case Some{_}: yes
    case None{}: Pair.generated(also,d,castle,s,other,c,b,sound,good)

def generate(+moves: Moves.Table, +also: Bool, +d: Nat, +castle: Bool, +s: I.Layout, +other: I.Layout, +c: B.Stock, +b: B.Book) -> B.Book:
  fallback(try_page(also,castle,s,Some{other},d,moves,c,b),also,d,castle,s,other,c,b)

def generated(+moves: Moves.Table, +also: Bool, +d: Nat, +castle: Bool, +s: I.Layout, +other: I.Layout,
    +c: B.Stock, +b: B.Book, +cert: Pair.Maps(), +valid: Moves.Good(64n,moves), +sound: B.Sound(c), +good: B.Good(b)) ->
    B.Good(generate(moves,also,d,castle,s,other,c,b)):
  fallback_good(try_page(also,castle,s,Some{other},d,moves,c,b),also,d,castle,s,other,c,b,sound,good,
    made(eligible(d),also,castle,s,Some{other},d,moves,c,b,propose,cert,valid,sound,good))
