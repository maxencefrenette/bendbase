import Base
import ./single_symmetry.bend as Sym
import ./array_image.bend as A
import ./wave_geometry.bend as G
import ./wave_index.bend as W
import ./wave_seed.bend as Seed
import ./wave_solve.bend as Solve
import ./wave_page.bend as B
import ./wave_seal.bend as S
import ./wave_single_index.bend as I
import ./wave_single_audit.bend as Audit
import ./wave_single_proof.bend as V
import ./wave_single_check.bend as Check
import ./three_man_layers.bend as T
import ./three_man_index.bend as Index
import ./clock_profile.bend as P
import ./move_targets.bend as Moves
import ./table_address.bend as Key
import ./king_safety.bend as K

def rate(u: Unit, e: Seed.Reset) -> U32: 2

def kind(k: U32) -> U32:
  match k:
    case 1: 2
    case 2: 1
    case 3: 3
    case _: 4

def encode(v: P.Profile) -> U32:
  match v:
    case P.WinIn{n}: U32.add(57,U32.shl(U32.from_nat(n)))
    case P.LossIn{n}: U32.add(56,U32.shl(U32.from_nat(n)))
    case P.Drawn{}: 1

def set(+i: U32, r: Array<U32> & Audit.Verdict) -> Array<U32>:
  (a,v) = r
  Seed.note(U32.shrn(i,2n),a,U32.shln(encode(Audit.score(v)),U32.to_nat(U32.shln(U32.and(i,3),3n))))

def place(on: Bool, +k: U32, p: U32, book: Moves.Table, a: Array<U32>) -> Array<U32>:
  match on:
    case False{}: a
    case True{}: set(I.slot(k),Audit.evaluate(20n,p,T.position(book,k),a))

# With only a king and rook, every white move relinquishes the right.
# Fill those states first, then solve black's moves into them.
def side(n: Nat, +turn: U32, +p: U32, +book: Moves.Table, a: Array<U32>) -> Array<U32>:
  match n:
    case 0n: a
    case 1n++j:
      +s = U32.from_nat(j)
      +x = G.choose(U32.is_lt(s,64),0,7)
      +k = I.key(True{},U32.or(U32.or(p,turn),U32.or(U32.or(262148,U32.shln(U32.and(s,63),6n)),U32.shln(x,12n))))
      side(j,turn,p,book,place(T.used(k),k,p,book,a))

def rights(t: U32, +p: U32, +book: Moves.Table, a: Array<U32>) -> Array<U32>:
  match t:
    case 3: side(128n,0,p,book,side(128n,524288,p,book,a))
    case _: a

def labels(+p: U32, book: Moves.Table) -> Array<U32>:
  +t = kind(Index.piece_code(p))
  rights(t,p,book,Solve.generate(~Unit,~rate,Unit{},W.Layout{t,7,True{},True{},64,64,7n}))

def assess(+s: B.Size, t: B.Page, q: S.Test) -> S.Test:
  (a,ok) = q
  S.combine(ok,S.audit(s,t,a))

def audit(+s: B.Size, n: Nat, p: U32, book: Moves.Table, t: B.Page, a: Array<U32>) -> S.Test:
  assess(s,t,Check.check(n,p,book,a))

def choose(ok: Bool, w: Nat, n: Nat, p: U32, t: B.Page) -> T.Table:
  match ok:
    case True{}: T.Compact{n,p,I.Scores{t}}
    case False{}: T.generate(w,100n,0n,p)

def finish(w: Nat, n: Nat, p: U32, t: B.Page, r: S.Test) -> T.Table:
  (_,ok) = r
  choose(ok,w,n,p,t)

def pack(+s: B.Size, w: Nat, +n: Nat, +p: U32, book: Moves.Table, +t: B.Page, a: Array<U32>) -> T.Table:
  finish(w,n,p,t,audit(s,n,p,book,t,a))

def assemble(+s: B.Size, w: Nat, n: Nat, p: U32, book: Moves.Table, r: Array<U32> & B.Page) -> T.Table:
  (a,t) = r
  pack(s,w,n,p,book,t,a)

def squares(+w: Nat) -> Nat: Bool.pick(Nat,Nat.is_ge(w,20n),64n,0n)

def ready(w: Nat, p: U32, depth: Nat) -> Bool:
  (Nat.is_ge(w,20n) && U32.is_lt(Index.piece_code(p),4)) && Sym.geometry(depth)

def make(active: Bool, w: Nat, +p: U32, n: Nat, d: Nat, propose: @+k:U32 -> Array<U32> & B.Page) -> T.Table:
  match active:
    case False{}: T.generate(w,100n,0n,p)
    case True{}: assemble(B.Mobile{},w,n,p,Moves.table(d),propose(p))

def prepare(+p: U32) -> Array<U32> & B.Page:
  B.build(B.Mobile{},labels(p,Moves.table(6n)))

def generate(+w: Nat, +p: U32) -> T.Table:
  make(ready(w,p,squares(w)),w,p,20n,6n,prepare)

def sealed(+s: B.Size, +t: B.Page, +m: A.Snapshot) -> Bool:
  S.checked(B.depth(s),Key.one(),Key.zero(),s,t,m)

def correct(+n: Nat, +p: U32, +book: Moves.Table, +m: A.Snapshot) -> Bool:
  V.checked(n,Key.one(),Key.zero(),n,p,book,m)

def audited(+s: B.Size, +n: Nat, +p: U32, +book: Moves.Table, +t: B.Page, +m: A.Snapshot) ->
    {audit(s,n,p,book,t,A.restore(m)) == (A.restore(m),correct(n,p,book,m) && sealed(s,t,m)) : S.Test}:
  +ok = correct(n,p,book,m)
  %Equal.sym(S.Test,Check.check(n,p,book,A.restore(m)),(A.restore(m),ok),Check.checked(n,p,book,m)) :
    {assess(s,t,_) == (A.restore(m),ok && sealed(s,t,m)) : S.Test}
  Equal.cong(S.Test,S.Test,x => S.combine(ok,x),S.audit(s,t,A.restore(m)),(A.restore(m),sealed(s,t,m)),S.audited(s,t,m))

def same(+s: B.Size, +t: B.Page, +m: A.Snapshot, size: {s == B.Mobile{} : B.Size}, ok: S.Good(s,t,m)) ->
    S.Good(B.Mobile{},t,m):
  %size : S.Good(_,t,m)
  ok

def chosen(geo: Sym.Geometry(), +s: B.Size, size: {s == B.Mobile{} : B.Size}, +ok: Bool, +w: Nat, +n: Nat, +p: U32, +d: Nat, +t: B.Page, +m: A.Snapshot,
    +yes: {correct(n,p,Moves.table(d),m) && sealed(s,t,m) == ok : Bool}) -> T.Valid(100n,0n,choose(ok,w,n,p,t)):
  match ok:
    case False{}: T.generated(w,100n,0n,p)
    case True{}:
      +l = sealed(s,t,m)
      +r = correct(n,p,Moves.table(d),m)
      V.valid(geo,n,p,d,m,t,K.and_left(r,l,yes),same(s,t,m,size,K.and_right(r,l,yes)),{==})

def packed(geo: Sym.Geometry(), +s: B.Size, size: {s == B.Mobile{} : B.Size}, +w: Nat, +n: Nat, +p: U32, +d: Nat, +t: B.Page, -a: Array<U32>, saved: A.Saved(a)) ->
    T.Valid(100n,0n,pack(s,w,n,p,Moves.table(d),t,a)):
  (+m,eq) = saved
  +book = Moves.table(d)
  +ok = correct(n,p,book,m) && sealed(s,t,m)
  %Equal.sym(Array<U32>,a,A.restore(m),eq) : T.Valid(100n,0n,pack(s,w,n,p,book,t,_))
  %Equal.sym(S.Test,audit(s,n,p,book,t,A.restore(m)),(A.restore(m),ok),audited(s,n,p,book,t,m)) :
    T.Valid(100n,0n,finish(w,n,p,t,_))
  chosen(geo,s,size,ok,w,n,p,d,t,m,{==})

def assembled(geo: Sym.Geometry(), +s: B.Size, size: {s == B.Mobile{} : B.Size}, +w: Nat, +n: Nat, +p: U32, +d: Nat, r: Array<U32> & B.Page) ->
    T.Valid(100n,0n,assemble(s,w,n,p,Moves.table(d),r)):
  (a,+t) = r
  packed(geo,s,size,w,n,p,d,t,a,A.image(a))

def made(+active: Bool, +depth: Nat, +w: Nat, +p: U32, +n: Nat, +d: Nat, propose: @+k:U32 -> Array<U32> & B.Page,
    ok: {ready(w,p,depth) == active : Bool}) ->
    T.Valid(100n,0n,make(active,w,p,n,d,propose)):
  match active:
    case False{}: T.generated(w,100n,0n,p)
    case True{}:
      +access = Nat.is_ge(w,20n) && U32.is_lt(Index.piece_code(p),4)
      assembled((depth,K.and_right(access,Sym.geometry(depth),ok)),B.Mobile{},{==},w,n,p,d,propose(p))

def generated(+w: Nat, +p: U32) -> T.Valid(100n,0n,generate(w,p)):
  made(ready(w,p,squares(w)),squares(w),w,p,20n,6n,prepare,{==})
