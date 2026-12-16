import Base
import ../laws/move_rules.bend as C
import ./pawn_cache.bend as B
import ./pawn_index.bend as I
import ./pawn_schedule.bend as Plan
import ./pawn_table.bend as Pawn
import ./pawn_successors.bend as Next
import ./paired_pawn_slices.bend as Pair
import ./wave_pawn_table.bend as Page
import ./move_targets.bend as Moves

# A job solves a file from promotion backwards. Other files never
# depend on its output until the two-pawn phase. Keep each job sequential
# so the parallel work queue can schedule whole files independently.
def other(v: Pawn.Visit) -> Maybe<&2,I.Layout>:
  match v:
    case Pawn.BothArmies{p}: Some{p}
    case _: None{}

def step(v: Pawn.Visit, book: Moves.Table, +c: Bool, +s: I.Layout, lower: B.Book, +b: B.Book) -> Maybe<&2,B.Book>:
  match v:
    case Pawn.AlreadyPaired{}: Some{b}
    case x:
      stock = Next.prepare(Next.keys(s),lower,b)
      Page.try_page(U32.is_lt(I.file_order(s),7),c,s,other(x),I.stored_width(c,s),book,stock,b)

def fresh(+peer: Maybe<&2,I.Layout>, +book: Moves.Table, +c: Bool, +s: I.Layout, +lower: B.Book, +b: B.Book,
    cert: Pair.Certified(Pair.Shared{book}), base: B.Good(lower), +good: B.Good(b)) ->
    Page.Good(Page.try_page(U32.is_lt(I.file_order(s),7),c,s,peer,I.stored_width(c,s),book,Next.prepare(Next.keys(s),lower,b),b)):
  (maps,valid) = cert
  +stock = Next.prepare(Next.keys(s),lower,b)
  +also = U32.is_lt(I.file_order(s),7)
  Page.made(Page.eligible(I.stored_width(c,s)),also,c,s,peer,I.stored_width(c,s),book,stock,b,Page.propose,
    maps,valid,Next.prepared(Next.keys(s),lower,b,base,good),good)

def stepped(+v: Pawn.Visit, +book: Moves.Table, +c: Bool, +s: I.Layout, +lower: B.Book, +b: B.Book,
    cert: Pair.Certified(Pair.Shared{book}), base: B.Good(lower), +good: B.Good(b)) ->
    Page.Good(step(v,book,c,s,lower,b)):
  match v:
    case Pawn.AlreadyPaired{}: good
    case Pawn.SinglePlane{}: fresh(None{},book,c,s,lower,b,cert,base,good)
    case Pawn.BothArmies{+p}: fresh(Some{p},book,c,s,lower,b,cert,base,good)

def visit(+s: I.Layout) -> Pawn.Visit: Pawn.half(I.mirrored(s),s)

def walk(xs: List<&2,I.Layout>, +book: Moves.Table, +c: Bool, +lower: B.Book, current: Maybe<&2,B.Book>) -> Maybe<&2,B.Book>:
  match xs current:
    case _ None{}: None{}
    case Nil{} _: current
    case +s <> tail Some{b}: walk(tail,book,c,lower,step(visit(s),book,c,s,lower,b))

def walked(+xs: List<&2,I.Layout>, +book: Moves.Table, +c: Bool, +lower: B.Book, +current: Maybe<&2,B.Book>,
    +cert: Pair.Certified(Pair.Shared{book}), +base: B.Good(lower), good: Page.Good(current)) ->
    Page.Good(walk(xs,book,c,lower,current)):
  match xs current:
    case _ None{}: Unit{}
    case Nil{} Some{_}: good
    case +s <> +tail Some{+b}:
      walked(tail,book,c,lower,step(visit(s),book,c,s,lower,b),cert,base,stepped(visit(s),book,c,s,lower,b,cert,base,good))

type Jobs is Data:
  Empty{}
  File{castle: Bool, layouts: List<&2,I.Layout>}
  Parallel{a: Jobs, b: Jobs}

def grid(+c: Bool, +xs: List<&2,I.Layout>) -> Jobs:
  Parallel{Parallel{File{c,Plan.bucket(3,0,xs)},File{c,Plan.bucket(3,1,xs)}},
    Parallel{File{c,Plan.bucket(3,2,xs)},File{c,Plan.bucket(3,3,xs)}}}

# A push preserves the unordered file pair. A capture or promotion
# uses the lower material, which is already complete. Keep mirrored
# pairs together. For x <= y and x+y <= 7 there are 8+6+4+2 choices.
def pair_id(+x: U32, y: U32) -> U32: U32.add(U32.mul(x,U32.sub(8,x)),y)

def by_file(+x: U32, +y: U32) -> U32:
  +mask = C.choose(U32.is_gt(U32.add(x,y),7),7,0)
  +a = U32.xor(x,mask)
  +b = U32.xor(y,mask)
  pair_id(U32.min(a,b),U32.max(a,b))

def pair(s: I.Layout) -> U32:
  match s:
    case I.WithPawn{_,x,_,y}: by_file(C.file(x),C.file(y))
    case _: 0

def select(+bit: U32, +value: U32, xs: List<&2,I.Layout>) -> List<&2,I.Layout>:
  match xs:
    case Nil{}: []
    case +s <> tail:
      List.filter.put(I.Layout,s,select(bit,value,tail),U32.is_eq(U32.and(pair(s),bit),value))

def pairs(n: Nat, +bit: U32, +xs: List<&2,I.Layout>) -> Jobs:
  match n xs:
    case _ Nil{}: Empty{}
    case 0n _: File{False{},xs}
    case 1n++d _:
      +b = U32.shl(bit)
      Parallel{pairs(d,b,select(bit,0,xs)),pairs(d,b,select(bit,bit,xs))}

def files(+g: Plan.Group) -> Jobs:
  match g:
    case Plan.WithPawns{_}: pairs(5n,1,Plan.layouts(g))
    case _: grid(Pawn.group_rights(True{},g),Plan.layouts(g))

def alternate(xs: List<&2,Plan.Group>, +first: Bool) -> List<&2,Plan.Group>:
  match xs:
    case Nil{}: []
    case g <> tail: List.filter.put(Plan.Group,g,alternate(tail,Bool.not(first)),first)

def rest(xs: List<&2,Plan.Group>) -> Jobs:
  match xs:
    case Nil{}: Empty{}
    case g <> t: Parallel{files(g),rest(t)}

def work(n: Nat, +xs: List<&2,Plan.Group>) -> Jobs:
  match n xs:
    case _ Nil{}: Empty{}
    case _ g <> Nil{}: files(g)
    case 0n g <> t: Parallel{files(g),rest(t)}
    case 1n++j _: Parallel{work(j,alternate(xs,True{})),work(j,alternate(xs,False{}))}

type Results is Data:
  ReadyFile{book: B.Book}
  Retry{castle: Bool, layouts: List<&2,I.Layout>}
  Both{left: Results, right: Results}

def Good(r: Results) -> Data:
  match r:
    case ReadyFile{b}: B.Good(b)
    case Retry{_,_}: Unit
    case Both{l,h}: Sigma<&2,&2,Good(l),_ => Good(h)>

def finish(c: Bool, xs: List<&2,I.Layout>, result: Maybe<&2,B.Book>) -> Results:
  match result:
    case Some{b}: ReadyFile{b}
    case None{}: Retry{c,xs}

def finished(+c: Bool, +xs: List<&2,I.Layout>, +result: Maybe<&2,B.Book>, ok: Page.Good(result)) -> Good(finish(c,xs,result)):
  match result:
    case Some{_}: ok
    case None{}: Unit{}

def job(mode: Pair.Mode, +c: Bool, +xs: List<&2,I.Layout>, lower: B.Book) -> Results:
  match mode:
    case Pair.Single{}: Retry{c,xs}
    case Pair.Shared{moves}: finish(c,xs,walk(xs,moves,c,lower,Some{B.Empty{}}))

def job_good(+mode: Pair.Mode, +c: Bool, +xs: List<&2,I.Layout>, +lower: B.Book, cert: Pair.Certified(mode), base: B.Good(lower)) ->
    Good(job(mode,c,xs,lower)):
  match mode:
    case Pair.Single{}: Unit{}
    case Pair.Shared{+moves}:
      finished(c,xs,walk(xs,moves,c,lower,Some{B.Empty{}}),walked(xs,moves,c,lower,Some{B.Empty{}},cert,base,Unit{}))

def run(xs: Jobs, +mode: Pair.Mode, +lower: B.Book) -> Results:
  match xs:
    case Empty{}: ReadyFile{B.Empty{}}
    case File{c,ls}: job(mode,c,ls,lower)
    case Parallel{a,b}:
      l r = run(a,mode,lower) run(b,mode,lower)
      Both{l,r}

def ran(+xs: Jobs, +mode: Pair.Mode, +lower: B.Book, +cert: Pair.Certified(mode), +base: B.Good(lower)) ->
    Good(run(xs,mode,lower)):
  match xs:
    case Empty{}: Unit{}
    case File{+c,+ls}: job_good(mode,c,ls,lower,cert,base)
    case Parallel{+a,+b}: (ran(a,mode,lower,cert,base),ran(b,mode,lower,cert,base))

def collect(r: Results, +mode: Pair.Mode, +w: Nat, +lower: B.Book) -> B.Book:
  match r:
    case ReadyFile{b}: b
    case Retry{c,xs}: Pawn.walk(mode,c,xs,w,lower,B.Empty{})
    case Both{l,h}: B.union(collect(l,mode,w,lower),collect(h,mode,w,lower))

def collected(+r: Results, +mode: Pair.Mode, +w: Nat, +lower: B.Book, +cert: Pair.Certified(mode), +base: B.Good(lower),
    ok: Good(r)) -> B.Good(collect(r,mode,w,lower)):
  match r:
    case ReadyFile{_}: ok
    case Retry{+c,+xs}: Pawn.walked(mode,c,xs,w,lower,B.Empty{},cert,base,Unit{})
    case Both{+l,+h}:
      (a,b) = ok
      B.union_good(collect(l,mode,w,lower),collect(h,mode,w,lower),
        collected(l,mode,w,lower,cert,base,a),collected(h,mode,w,lower,cert,base,b))

def batch(+mode: Pair.Mode, xs: List<&2,Plan.Group>, w: Nat, +lower: B.Book) -> B.Book:
  collect(run(work(3n,xs),mode,lower),mode,w,lower)

def batch_good(+mode: Pair.Mode, +xs: List<&2,Plan.Group>, +w: Nat, +lower: B.Book, +cert: Pair.Certified(mode), +base: B.Good(lower)) ->
    B.Good(batch(mode,xs,w,lower)):
  +tasks = work(3n,xs)
  collected(run(tasks,mode,lower),mode,w,lower,cert,base,ran(tasks,mode,lower,cert,base))


def alone(+m: Pair.Mode, xs: List<&2,I.Layout>, +lower: B.Book) -> B.Book:
  B.union(collect(run(grid(False{},xs),m,lower),m,13n,lower),lower)

def independent(+m: Pair.Mode, +xs: List<&2,I.Layout>, +lower: B.Book, +cert: Pair.Certified(m), +base: B.Good(lower)) ->
    B.Good(alone(m,xs,lower)):
  +tasks = grid(False{},xs)
  +r = run(tasks,m,lower)
  B.union_good(collect(r,m,13n,lower),lower,
    collected(r,m,13n,lower,cert,base,ran(tasks,m,lower,cert,base)),base)
