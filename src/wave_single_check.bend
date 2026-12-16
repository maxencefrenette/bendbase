import Base
import ./single_symmetry.bend as Sym
import ./wave_walk.bend as Loop
import ./array_image.bend as A
import ./wave_page.bend as B
import ./wave_seal.bend as S
import ./wave_single_index.bend as I
import ./wave_single_audit.bend as Audit
import ./wave_single_proof.bend as V
import ./three_man_layers.bend as T
import ./move_targets.bend as Moves
import ./table_address.bend as Key

# Keep the affine label array in place while checking the move equations.
def answer(v: U32, z: Array<U32> & Audit.Verdict) -> S.Test:
  (a,r) = z
  (a,V.test(v,r))

def compare(f: U32, r: Bool, k: U32, j: U32, v: U32, i: U32, pair: Array<U32> & U32) -> S.Test:
  (a,x) = pair
  (a,V.reuse(f,r,k,j,v,B.place(x,B.lane(i))))

def mirror(f: U32, r: Bool, k: U32, +j: U32, v: U32, a: Array<U32>) -> S.Test:
  +i = I.slot(j)
  compare(f,r,k,j,v,i,Array.get(U32,a,B.location(B.Mobile{},i)))

def inspect(direct: Bool, +n: Nat, +p: U32, +k: U32, book: Moves.Table, v: U32, a: Array<U32>) -> S.Test:
  match direct:
    case True{}: answer(v,Audit.evaluate(n,p,T.position(book,k),a))
    case False{}:
      +r = Bool.not(Sym.owner(k))
      +f = Sym.orientation(r,k)
      mirror(f,r,k,Sym.target(n,p,Sym.proposal(f,r,k)),v,a)

def inspected(+direct: Bool, +n: Nat, +p: U32, +k: U32, +book: Moves.Table, +v: U32, +m: A.Snapshot) ->
    {inspect(direct,n,p,k,book,v,A.restore(m)) == (A.restore(m),V.inspect(direct,n,p,k,book,v,m)) : S.Test}:
  match direct:
    case True{}:
      +node = T.position(book,k)
      Equal.cong(Array<U32> & Audit.Verdict,S.Test,x => answer(v,x),
        Audit.evaluate(n,p,node,A.restore(m)),(A.restore(m),Audit.result(n,p,node,m)),Audit.evaluated(n,p,node,m))
    case False{}:
      +r = Bool.not(Sym.owner(k))
      +f = Sym.orientation(r,k)
      +j = Sym.target(n,p,Sym.proposal(f,r,k))
      +i = I.slot(j)
      +b = B.location(B.Mobile{},i)
      Equal.cong(Array<U32> & U32,S.Test,x => compare(f,r,k,j,v,i,x),
        Array.get(U32,A.restore(m),b),(A.restore(m),A.read(m,b)),A.exact(m,b))

def verify(on: Bool, n: Nat, p: U32, +k: U32, book: Moves.Table, v: U32, a: Array<U32>) -> S.Test:
  match on:
    case False{}: (a,True{})
    case True{}: inspect(Sym.direct(k),n,p,k,book,v,a)

def verified(+on: Bool, +n: Nat, +p: U32, +k: U32, +book: Moves.Table, +v: U32, +m: A.Snapshot) ->
    {verify(on,n,p,k,book,v,A.restore(m)) == (A.restore(m),V.verify(on,n,p,k,book,v,m)) : S.Test}:
  match on:
    case False{}: {==}
    case True{}: inspected(Sym.direct(k),n,p,k,book,v,m)

def label(n: Nat, p: U32, +k: U32, book: Moves.Table, +v: U32, a: Array<U32>) -> S.Test:
  +on = U32.is_ne(v,0)
  S.combine(S.present(on,T.used(k)),verify(on,n,p,k,book,v,a))

def take(n: Nat, p: U32, k: U32, book: Moves.Table, j: U32, r: Array<U32> & U32) -> S.Test:
  (a,x) = r
  label(n,p,k,book,B.place(x,B.lane(j)),a)

def slot(active: Bool, n: Nat, p: U32, +k: U32, book: Moves.Table, a: Array<U32>) -> S.Test:
  match active:
    case False{}: (a,True{})
    case True{}:
      +j = I.slot(k)
      take(n,p,k,book,j,Array.get(U32,a,B.location(B.Mobile{},j)))

def tested(+active: Bool, +n: Nat, +p: U32, +k: U32, +book: Moves.Table, +m: A.Snapshot) ->
    {slot(active,n,p,k,book,A.restore(m)) == (A.restore(m),V.verify_slot(active,n,p,k,book,m)) : S.Test}:
  match active:
    case False{}: {==}
    case True{}:
      +j = I.slot(k)
      +i = B.location(B.Mobile{},j)
      +v = S.raw(B.Mobile{},m,j)
      +on = U32.is_ne(v,0)
      %Equal.sym(Array<U32> & U32,Array.get(U32,A.restore(m),i),(A.restore(m),A.read(m,i)),A.exact(m,i)) :
        {take(n,p,k,book,j,_) == (A.restore(m),V.verify_slot(True{},n,p,k,book,m)) : S.Test}
      Equal.cong(S.Test,S.Test,x => S.combine(S.present(on,T.used(k)),x),verify(on,n,p,k,book,v,A.restore(m)),
        (A.restore(m),V.verify(on,n,p,k,book,v,m)),verified(on,n,p,k,book,v,m))

def after(n: Nat, p: U32, +k: U32, book: Moves.Table, r: S.Test) -> S.Test:
  (a,l) = r
  S.combine(l,slot(I.available(True{},k),n,p,k,book,a))

def entry(+n: Nat, +p: U32, +k: U32, +book: Moves.Table, a: Array<U32>) -> S.Test:
  +j = I.key(False{},k)
  after(n,p,I.key(True{},k),book,slot(I.available(False{},j),n,p,j,book,a))

def entered(+n: Nat, +p: U32, +i: Key.Key, +book: Moves.Table, +m: A.Snapshot) ->
    {entry(n,p,U32.or(p,Key.low(i)),book,A.restore(m)) == (A.restore(m),V.checked(0n,Key.zero(),i,n,p,book,m)) : S.Test}:
  +k = U32.or(p,Key.low(i))
  +u = I.key(False{},k)
  +w = I.key(True{},k)
  +l = V.check(n,p,book,m,False{},u)
  +r = V.check(n,p,book,m,True{},w)
  +a = I.available(False{},u)
  +b = I.available(True{},w)
  %Equal.sym(S.Test,slot(a,n,p,u,book,A.restore(m)),(A.restore(m),l),tested(a,n,p,u,book,m)) :
    {after(n,p,w,book,_) == (A.restore(m),l && r) : S.Test}
  Equal.cong(S.Test,S.Test,x => S.combine(l,x),slot(b,n,p,w,book,A.restore(m)),(A.restore(m),r),tested(b,n,p,w,book,m))

type Job is Data:
  Job{width: Nat, prefix: U32, book: Moves.Table}

def leaf(job: Job, +k: Key.Key, a: Array<U32>) -> S.Test:
  match job:
    case Job{n,+p,book}: entry(n,p,U32.or(p,Key.low(k)),book,a)

def walk(len: Nat, bit: Key.Key, i: Key.Key, n: Nat, p: U32, book: Moves.Table, state: S.State) -> S.Test:
  Loop.walk(~Job,~leaf,len,bit,i,Job{n,p,book},state)

def walked(+len: Nat, +bit: Key.Key, +prefix: Key.Key, +n: Nat, +p: U32, +book: Moves.Table, +m: A.Snapshot, +prev: Maybe<&2,Bool>) ->
    {walk(len,bit,prefix,n,p,book,(A.restore(m),prev)) ==
      S.apply(prev,(A.restore(m),V.checked(len,bit,prefix,n,p,book,m))) : S.Test}:
  match len:
    case 0n:
      +k = U32.or(p,Key.low(prefix))
      Equal.cong(S.Test,S.Test,r => S.apply(prev,r),entry(n,p,k,book,A.restore(m)),
        (A.restore(m),V.checked(0n,bit,prefix,n,p,book,m)),entered(n,p,prefix,book,m))
    case 1n++d:
      +z = Key.double(bit)
      +j = Key.combine(prefix,bit)
      +l = V.checked(d,z,prefix,n,p,book,m)
      +r = V.checked(d,z,j,n,p,book,m)
      %Equal.sym(S.Test,walk(1n+d,bit,prefix,n,p,book,(A.restore(m),prev)),
        S.apply(prev,walk(d,z,j,n,p,book,S.left(walk(d,z,prefix,n,p,book,(A.restore(m),None{}))))),
        Loop.split(~Job,~leaf,d,bit,prefix,Job{n,p,book},A.restore(m),prev)) :
        {_ == S.apply(prev,(A.restore(m),l && r)) : S.Test}
      %Equal.sym(S.Test,walk(d,z,prefix,n,p,book,(A.restore(m),None{})),(A.restore(m),l),walked(d,z,prefix,n,p,book,m,None{})) :
        {S.apply(prev,walk(d,z,j,n,p,book,S.left(_))) == S.apply(prev,(A.restore(m),l && r)) : S.Test}
      Equal.cong(S.Test,S.Test,x => S.apply(prev,x),
        walk(d,z,j,n,p,book,(A.restore(m),Some{l})),(A.restore(m),l && r),walked(d,z,j,n,p,book,m,Some{l}))

# Split once at the low placement bit. Both walks read the same
# proposed labels and return their checks independently.
def finish(l: S.Test, r: S.Test) -> S.Test:
  (_,yes) = l
  S.combine(yes,r)

def parts(+j: Nat, +p: U32, +book: Moves.Table, pair: Array<U32> & Array<U32>) -> S.Test:
  (a,b) = pair
  +z = Key.double(Key.one())
  l r = walk(j,z,Key.zero(),1n+j,p,book,(a,None{})) walk(j,z,Key.combine(Key.zero(),Key.one()),1n+j,p,book,(b,None{}))
  finish(l,r)

def check(n: Nat, p: U32, book: Moves.Table, a: Array<U32>) -> S.Test:
  match n:
    case 0n: walk(0n,Key.one(),Key.zero(),0n,p,book,(a,None{}))
    case 1n+j: parts(j,p,book,Array.clone(U32,a))

def checked(+n: Nat, +p: U32, +book: Moves.Table, +m: A.Snapshot) ->
    {check(n,p,book,A.restore(m)) == (A.restore(m),V.checked(n,Key.one(),Key.zero(),n,p,book,m)) : S.Test}:
  match n:
    case 0n: walked(n,Key.one(),Key.zero(),n,p,book,m,None{})
    case 1n++j:
      +z = Key.double(Key.one())
      +k = Key.combine(Key.zero(),Key.one())
      +l = V.checked(j,z,Key.zero(),n,p,book,m)
      +r = V.checked(j,z,k,n,p,book,m)
      %Equal.sym(Array<U32> & Array<U32>,Array.clone(U32,A.restore(m)),(A.restore(m),A.restore(m)),A.copies(m)) :
        {parts(j,p,book,_) == (A.restore(m),l && r) : S.Test}
      %Equal.sym(S.Test,walk(j,z,Key.zero(),n,p,book,(A.restore(m),None{})),(A.restore(m),l),walked(j,z,Key.zero(),n,p,book,m,None{})) :
        {finish(_,walk(j,z,k,n,p,book,(A.restore(m),None{}))) == (A.restore(m),l && r) : S.Test}
      Equal.cong(S.Test,S.Test,x => S.combine(l,x),walk(j,z,k,n,p,book,(A.restore(m),None{})),
        (A.restore(m),r),walked(j,z,k,n,p,book,m,None{}))
