import Base
import ../laws/laws.bend as L
import ./array_image.bend as A
import ./clock_profile.bend as P
import ./wave_page.bend as B
import ./three_man_index.bend as I
import ./wdl_trie.bend as T
import ./table_address.bend as Key
import ./address_bits.bend as Bits
import ./king_safety.bend as K

# The proposal may use any packing scheme. Verify the sixteen decoded
# scores against the four label words before releasing the label array.
def equal(+x: L.WDL, +y: L.WDL) -> Bool: I.yes({x == y : L.WDL}, T.equal(x, y))

def present(+x: Bool, +y: Bool) -> Bool: I.yes({x == y : Bool}, I.same_bool(x,y))

# A decisive label is visible if its distance is less than the
# remaining horizon. Use one native comparison for this test.
def fast(+r: Nat, p: P.Profile) -> L.WDL:
  match p:
    case P.Drawn{}: L.Draw{}
    case P.WinIn{n}: Bool.pick(L.WDL,Nat.is_lt(n,r),L.Win{},L.Draw{})
    case P.LossIn{n}: Bool.pick(L.WDL,Nat.is_lt(n,r),L.Loss{},L.Draw{})

def limit(+r: Nat, +n: Nat, +v: L.WDL) ->
    {Bool.pick(L.WDL,Nat.is_lt(n,r),v,L.Draw{}) == P.after(r,n,v) : L.WDL}:
  match r n:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n++j 1n++d: limit(j,d,v)

def horizon(+r: Nat, +p: P.Profile) -> {fast(r,p) == P.value(r,p) : L.WDL}:
  match p:
    case P.Drawn{}: {==}
    case P.WinIn{+n}: limit(r,n,L.Win{})
    case P.LossIn{+n}: limit(r,n,L.Loss{})

# Besides the initial score, certify the score that follows the first
# quiet ply. This lets an en-passant plane reuse the same ordinary page.
def clocks(+v: L.WDL, +p: P.Profile) -> Bool:
  equal(v,fast(100n,p)) && equal(v,fast(99n,p))

def budget(next: Bool) -> Nat:
  match next:
    case False{}: 100n
    case True{}: 99n

def holds(+next: Bool, +x: L.WDL, +p: P.Profile, ok: {clocks(x,p) == True{} : Bool}) ->
    {equal(x,fast(budget(next),p)) == True{} : Bool}:
  match next:
    case False{}: K.and_left(equal(x,fast(100n,p)),equal(x,fast(99n,p)),ok)
    case True{}: K.and_right(equal(x,fast(100n,p)),equal(x,fast(99n,p)),ok)

def check(+v: U32, +j: U32, +x: U32, +r: U32) -> Bool:
  clocks(B.at(v, j, r), B.profile(B.place(x, r))) &&
    present(U32.is_ne(B.bits(v,j,r),3),U32.is_ne(B.place(x,r),0))

def row(+v: U32, +j: U32, +x: U32) -> Bool:
  match v:
    case U32{_}: (check(v,j,x,0) && check(v,j,x,1)) && (check(v,j,x,2) && check(v,j,x,3))

def lanes(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +i: Bool, +j: Bool, ok: {(a && b) && (c && d) == True{} : Bool}) ->
    {Bool.pick(Bool, i, Bool.pick(Bool, j, d, c), Bool.pick(Bool, j, b, a)) == True{} : Bool}:
  match i j:
    case False{} False{}: K.and_left(a,b,K.and_left(a && b,c && d,ok))
    case False{} True{}: K.and_right(a,b,K.and_left(a && b,c && d,ok))
    case True{} False{}: K.and_left(c,d,K.and_right(a && b,c && d,ok))
    case True{} True{}: K.and_right(c,d,K.and_right(a && b,c && d,ok))

# Pick a lane before instantiating its board and array reads.
def choose(~X: Data, ~f: X -> U32 -> U32 -> U32 -> Bool, +x: X, +y: U32, +z: U32, +a: Bool, +b: Bool, ok: {(f(x,y,z,0) && f(x,y,z,1)) && (f(x,y,z,2) && f(x,y,z,3)) == True{} : Bool}) ->
    {f(x,y,z,B.select(a,b)) == True{} : Bool}:
  match a b:
    case False{} False{}: lanes(f(x,y,z,0),f(x,y,z,1),f(x,y,z,2),f(x,y,z,3),a,b,ok)
    case False{} True{}: lanes(f(x,y,z,0),f(x,y,z,1),f(x,y,z,2),f(x,y,z,3),a,b,ok)
    case True{} False{}: lanes(f(x,y,z,0),f(x,y,z,1),f(x,y,z,2),f(x,y,z,3),a,b,ok)
    case True{} True{}: lanes(f(x,y,z,0),f(x,y,z,1),f(x,y,z,2),f(x,y,z,3),a,b,ok)

def lane(+v: U32, +j: U32, +x: U32, +a: Bool, +b: Bool, +ok: {row(v,j,x) == True{} : Bool}) ->
    {check(v, j, x, B.select(a,b)) == True{} : Bool}:
  match v:
    case U32{_}: choose(~U32,~(u => v => w => r => check(u,v,w,r)),v,j,x,a,b,ok)

def code(m: A.Snapshot, i: U32, +v: U32, +j: U32) -> Bool:
  row(v, j, A.read(m, B.cell(i, j)))

def entries(+m: A.Snapshot, +i: U32, +v: U32) -> Bool:
  (code(m,i,v,0) && code(m,i,v,1)) && (code(m,i,v,2) && code(m,i,v,3))

def select(+m: A.Snapshot, +i: U32, +v: U32, +a: Bool, +b: Bool, +ok: {entries(m,i,v) == True{} : Bool}) ->
    {code(m, i, v, B.select(a,b)) == True{} : Bool}:
  choose(~A.Snapshot,~(u => v => w => r => code(u,v,w,r)),m,i,v,a,b,ok)

def checked(n: Nat, +bit: Key.Key, +prefix: Key.Key, +s: B.Size, +t: B.Page, +m: A.Snapshot) -> Bool:
  match n:
    case 0n: entries(m, Key.low(prefix), B.word(s,t,Key.low(prefix)))
    case 1n++j:
      +next = Key.double(bit)
      checked(j,next,prefix,s,t,m) && checked(j,next,Key.combine(prefix,bit),s,t,m)

def side(+h: Bool, +n: Nat, +bit: Key.Key, +prefix: Key.Key, +s: B.Size, +t: B.Page, +m: A.Snapshot,
    ok: {checked(1n+n,bit,prefix,s,t,m) == True{} : Bool}) ->
    {checked(n,Key.double(bit),T.next_prefix(h,bit,prefix),s,t,m) == True{} : Bool}:
  match h:
    case False{}: K.and_left(checked(n,Key.double(bit),prefix,s,t,m),checked(n,Key.double(bit),Key.combine(prefix,bit),s,t,m),ok)
    case True{}: K.and_right(checked(n,Key.double(bit),prefix,s,t,m),checked(n,Key.double(bit),Key.combine(prefix,bit),s,t,m),ok)

def follow(+n: Nat, +bit: Key.Key, +prefix: Key.Key, +s: B.Size, +t: B.Page, +m: A.Snapshot, +k: Key.Key,
    +ok: {checked(n,bit,prefix,s,t,m) == True{} : Bool}) ->
    {entries(m, Key.low(T.address(n,bit,prefix,k)), B.word(s,t,Key.low(T.address(n,bit,prefix,k)))) == True{} : Bool}:
  match n:
    case 0n: ok
    case 1n++j:
      follow(j, Key.double(bit), T.next_prefix(Key.odd(k),bit,prefix), s, t, m, Key.half(k),
        side(Key.odd(k), j, bit, prefix, s, t, m, ok))

def Good(+s: B.Size, t: B.Page, m: A.Snapshot) -> Data:
  {checked(B.depth(s),Key.one(),Key.zero(),s,t,m) == True{} : Bool}

def index(+s: B.Size, +k: U32) -> {B.index(s,k) == U32.and(Bits.mask(B.depth(s)),k) : U32}:
  match s:
    case B.Kings{}: {==}
    case B.Mobile{}: {==}
    case B.Pair{}: {==}

def fits(+s: B.Size) -> {Bits.fits(B.depth(s)) == True{} : Bool}:
  match s:
    case B.Kings{}: {==}
    case B.Mobile{}: {==}
    case B.Pair{}: {==}

def address(+s: B.Size, +k: U32) -> {Key.small(B.index(s,k)) == Bits.initial(B.depth(s),k) : Key.Key}:
  +n = B.depth(s)
  %Equal.sym(U32,B.index(s,k),U32.and(Bits.mask(n),k),index(s,k)) :
    {Key.small(_) == Bits.initial(n,k) : Key.Key}
  Equal.sym(Key.Key, Bits.initial(n,k), Key.small(U32.and(Bits.mask(n),k)), Bits.exact(n,k,fits(s)))

def found(+s: B.Size, +t: B.Page, +m: A.Snapshot, +k: U32, ok: Good(s,t,m)) ->
    {entries(m, B.index(s,k), B.word(s,t,B.index(s,k))) == True{} : Bool}:
  %Equal.sym(Key.Key,Key.small(B.index(s,k)),Bits.initial(B.depth(s),k),address(s,k)) : {entries(m, Key.low(_), B.word(s,t,Key.low(_))) == True{} : Bool}
  follow(B.depth(s), Key.one(), Key.zero(), s, t, m, Key.small(k), ok)

def value(s: B.Size, m: A.Snapshot, +k: U32) -> P.Profile:
  B.profile(B.place(A.read(m, B.location(s,k)), B.lane(k)))

def raw(s: B.Size, m: A.Snapshot, +k: U32) -> U32:
  B.place(A.read(m, B.location(s,k)), B.lane(k))

def proof(+s: B.Size, +t: B.Page, +m: A.Snapshot, +k: U32, ok: Good(s,t,m)) ->
    {clocks(B.read(s,t,k),value(s,m,k)) && present(U32.is_ne(B.raw(s,t,k),3),U32.is_ne(raw(s,m,k),0)) == True{} : Bool}:
  +i = B.index(s,U32.shrn(k,4n))
  +v = B.word(s,t,i)
  +j = B.column(k)
  +x = A.read(m,B.cell(i,j))
  entry = select(m,i,v,B.bit(k,8),B.bit(k,4),found(s,t,m,U32.shrn(k,4n),ok))
  lane(v,j,x,B.bit(k,2),B.bit(k,1),entry)

def certified(+next: Bool, +s: B.Size, +t: B.Page, +m: A.Snapshot, +k: U32, ok: Good(s,t,m)) ->
    {B.read(s,t,k) == P.value(budget(next),value(s,m,k)) : L.WDL}:
  +x = B.read(s,t,k)
  +p = value(s,m,k)
  +y = fast(budget(next),p)
  +pre = present(U32.is_ne(B.raw(s,t,k),3),U32.is_ne(raw(s,m,k),0))
  yes = holds(next,x,p,K.and_left(clocks(x,p),pre,proof(s,t,m,k,ok)))
  Equal.trans(L.WDL,x,y,P.value(budget(next),p),I.witness({x == y : L.WDL},T.equal(x,y),yes),horizon(budget(next),p))

def exact(+s: B.Size, +t: B.Page, +m: A.Snapshot, +k: U32, ok: Good(s,t,m)) ->
    {B.read(s,t,k) == P.value(100n,value(s,m,k)) : L.WDL}:
  certified(False{},s,t,m,k,ok)

def active(+s: B.Size, +t: B.Page, +m: A.Snapshot, +k: U32, ok: Good(s,t,m)) ->
    {U32.is_ne(B.raw(s,t,k),3) == U32.is_ne(raw(s,m,k),0) : Bool}:
  +x = U32.is_ne(B.raw(s,t,k),3)
  +y = U32.is_ne(raw(s,m,k),0)
  +p = clocks(B.read(s,t,k),value(s,m,k))
  I.witness({x == y : Bool}, I.same_bool(x,y), K.and_right(p,present(x,y),proof(s,t,m,k,ok)))

def lookup(+s: B.Size, +k: U32, +m: A.Snapshot) ->
    {B.lookup(s,k,A.restore(m)) == (A.restore(m),value(s,m,k)) : Array<U32> & P.Profile}:
  +i = B.location(s,k)
  Equal.cong(Array<U32> & U32, Array<U32> & P.Profile, v => B.decoded(k,v),
    Array.get(U32,A.restore(m),i),(A.restore(m),A.read(m,i)),A.exact(m,i))


def Test() -> Type: Array<U32> & Bool

def combine(l: Bool, r: Test) -> Test:
  (a, ok) = r
  (a, l && ok)

def inspect(v: U32, j: U32, r: Array<U32> & U32) -> Test:
  (a, x) = r
  (a, row(v,j,x))

def unit(+i: U32, v: U32, +j: U32, a: Array<U32>) -> Test:
  inspect(v,j,a[B.cell(i,j)])

def next(i: U32, v: U32, j: U32, l: Test) -> Test:
  (a, left) = l
  combine(left, unit(i,v,j,a))

def two(+i: U32, +v: U32, j: U32, k: U32, a: Array<U32>) -> Test:
  next(i,v,k,unit(i,v,j,a))

def rest(i: U32, v: U32, l: Test) -> Test:
  (a, left) = l
  combine(left, two(i,v,2,3,a))

def entry(+i: U32, +v: U32, a: Array<U32>) -> Test:
  rest(i,v,two(i,v,0,1,a))

def State() -> Type: Array<U32> & Maybe<&2, Bool>

def apply(prev: Maybe<&2, Bool>, r: Test) -> Test:
  match prev:
    case None{}: r
    case Some{p}: combine(p,r)

def left(r: Test) -> State:
  (a, ok) = r
  (a, Some{ok})

def walk(n: Nat, +bit: U32, +i: U32, +s: B.Size, +t: B.Page, state: State) -> Test:
  match n:
    case 0n:
      (a, prev) = state
      apply(prev,entry(i,B.word(s,t,i),a))
    case 1n++d:
      (a, prev) = state
      +stride = U32.shl(bit)
      l = walk(d,stride,i,s,t,(a,None{}))
      apply(prev, walk(d,stride,U32.or(i,bit),s,t,left(l)))

def inspected(+m: A.Snapshot, +i: U32, +v: U32, +j: U32) ->
    {unit(i,v,j,A.restore(m)) == (A.restore(m),code(m,i,v,j)) : Test}:
  +k = B.cell(i,j)
  Equal.cong(Array<U32> & U32, Test, r => inspect(v,j,r), Array.get(U32,A.restore(m),k), (A.restore(m),A.read(m,k)), A.exact(m,k))

def both(+m: A.Snapshot, +i: U32, +v: U32, +j: U32, +k: U32) ->
    {two(i,v,j,k,A.restore(m)) == (A.restore(m),code(m,i,v,j) && code(m,i,v,k)) : Test}:
  %Equal.sym(Test,unit(i,v,j,A.restore(m)),(A.restore(m),code(m,i,v,j)),inspected(m,i,v,j)) :
    {next(i,v,k,_) == (A.restore(m),code(m,i,v,j) && code(m,i,v,k)) : Test}
  Equal.cong(Test,Test,r => combine(code(m,i,v,j),r),
    unit(i,v,k,A.restore(m)),(A.restore(m),code(m,i,v,k)),inspected(m,i,v,k))

def entered(+m: A.Snapshot, +i: U32, +v: U32) ->
    {entry(i,v,A.restore(m)) == (A.restore(m),entries(m,i,v)) : Test}:
  +p = code(m,i,v,0) && code(m,i,v,1)
  +q = code(m,i,v,2) && code(m,i,v,3)
  %Equal.sym(Test,two(i,v,0,1,A.restore(m)),(A.restore(m),p),both(m,i,v,0,1)) :
    {rest(i,v,_) == (A.restore(m),entries(m,i,v)) : Test}
  Equal.cong(Test,Test,r => combine(p,r),two(i,v,2,3,A.restore(m)),(A.restore(m),q),both(m,i,v,2,3))

def walked(+n: Nat, +bit: Key.Key, +prefix: Key.Key, +s: B.Size, +t: B.Page, +m: A.Snapshot, +prev: Maybe<&2,Bool>) ->
    {walk(n,Key.low(bit),Key.low(prefix),s,t,(A.restore(m),prev)) ==
      apply(prev,(A.restore(m),checked(n,bit,prefix,s,t,m))) : Test}:
  match n bit prefix:
    case 0n _ _:
      +i = Key.low(prefix)
      +v = B.word(s,t,i)
      Equal.cong(Test,Test,r => apply(prev,r),entry(i,v,A.restore(m)),(A.restore(m),entries(m,i,v)),entered(m,i,v))
    case 1n++d Key.Words{+b,_,_} Key.Words{+i,_,_}:
      +z = Key.double(bit)
      +j = Key.combine(prefix,bit)
      +l = checked(d,z,prefix,s,t,m)
      +r = checked(d,z,j,s,t,m)
      %Equal.sym(Test,walk(d,U32.shl(b),i,s,t,(A.restore(m),None{})),(A.restore(m),l),walked(d,z,prefix,s,t,m,None{})) :
        {apply(prev,walk(d,U32.shl(b),U32.or(i,b),s,t,left(_))) == apply(prev,(A.restore(m),l && r)) : Test}
      Equal.cong(Test,Test,x => apply(prev,x),
        walk(d,U32.shl(b),U32.or(i,b),s,t,(A.restore(m),Some{l})),(A.restore(m),l && r),walked(d,z,j,s,t,m,Some{l}))

def audit(+s: B.Size, t: B.Page, a: Array<U32>) -> Test:
  walk(B.depth(s),1,0,s,t,(a,None{}))

def audited(+s: B.Size, +t: B.Page, +m: A.Snapshot) ->
    {audit(s,t,A.restore(m)) == (A.restore(m),checked(B.depth(s),Key.one(),Key.zero(),s,t,m)) : Test}:
  walked(B.depth(s),Key.one(),Key.zero(),s,t,m,None{})
