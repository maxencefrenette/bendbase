import Base
import ./clock_profile.bend as P
import ./array_image.bend as A
import ./square_range.bend as Range
import ./wave_index.bend as W
import ./wave_geometry.bend as G
import ./wave_map.bend as Path
import ./wave_seal.bend as S
import ./wave_page.bend as B
import ./four_man_index.bend as I
import ./king_safety.bend as K
import ./kvk_move.bend as Move

# The index depends only on the two kings. Keep its 64 by 64 matrix
# in unused rows 508 and 509. Base 48 leaves both bytes below 56, so
# each still decodes as a draw. Check both the matrix and the WDL page.
def address(x: U32, y: U32) -> U32: U32.add(1040384, W.kings(x,y))

def number(+x: U32, +y: U32) -> U32: G.choose(G.far(x,y),W.group(x,y),511)

def pack(x: U32) -> U32:
  +v = U32.inc(x)
  U32.add(v, U32.mul(208,U32.div(v,48)))

def row(+v: U32) -> U32: U32.sub(v, U32.inc(U32.mul(208,U32.shrn(v,8n))))

def fill(n: Nat, a: Array<U32>) -> Array<U32>:
  match n:
    case 0n: a
    case 1n++j:
      +x = U32.shrn(U32.from_nat(j),6n)
      +y = U32.and(U32.from_nat(j),63)
      a[address(x,y)] <- pack(number(x,y))
      fill(j,a)

type Row is Data:
  Row{m: A.Snapshot, x: U32}

type Matrix is Data:
  Matrix{n: Nat, m: A.Snapshot}

def valid(+r: Row, +y: U32) -> Bool:
  match r:
    case Row{m,+x}: U32.is_eq(row(A.read(m,address(x,y))),number(x,y))

def line(+q: Matrix, +x: U32) -> Bool:
  match q:
    case Matrix{n,m}: Range.every(~Row,~valid,n,Row{m,x})

def all(+n: Nat, m: A.Snapshot) -> Bool:
  Range.every(~Matrix,~line,n,Matrix{n,m})

def tested(+x: U32, +y: U32, v: Array<U32> & U32) -> S.Test:
  (a,n) = v
  (a,U32.is_eq(row(n),number(x,y)))

def inner(n: Nat, +x: U32, state: S.State) -> S.Test:
  match n:
    case 0n:
      (a,prev) = state
      S.apply(prev,(a,True{}))
    case 1n++j:
      (a,prev) = state
      +y = U32.from_nat(j)
      S.apply(prev,inner(j,x,S.left(tested(x,y,a[address(x,y)]))))

def outer(n: Nat, +width: Nat, state: S.State) -> S.Test:
  match n:
    case 0n:
      (a,prev) = state
      S.apply(prev,(a,True{}))
    case 1n++j:
      (a,prev) = state
      S.apply(prev,outer(j,width,S.left(inner(width,U32.from_nat(j),(a,None{})))))

def cached(m: A.Snapshot, x: U32, y: U32) -> U32: row(A.read(m,address(x,y)))

def inside(+n: Nat, +x: U32, +m: A.Snapshot, +prev: Maybe<&2,Bool>) ->
    {inner(n,x,(A.restore(m),prev)) == S.apply(prev,(A.restore(m),Range.every(~Row,~valid,n,Row{m,x}))) : S.Test}:
  match n:
    case 0n: {==}
    case 1n++j:
      +y = U32.from_nat(j)
      +q = {Row{m,x} : Row}
      +i = address(x,y)
      %Equal.sym(Array<U32> & U32,Array.get(U32,A.restore(m),i),(A.restore(m),A.read(m,i)),A.exact(m,i)) :
        {S.apply(prev,inner(j,x,S.left(tested(x,y,_)))) == S.apply(prev,(A.restore(m),Range.every(~Row,~valid,n,q))) : S.Test}
      Equal.cong(S.Test,S.Test,v => S.apply(prev,v),inner(j,x,(A.restore(m),Some{valid(q,y)})),
        (A.restore(m),Range.every(~Row,~valid,n,q)),inside(j,x,m,Some{valid(q,y)}))

def inspected(+n: Nat, +d: Nat, +m: A.Snapshot, +prev: Maybe<&2,Bool>) ->
    {outer(n,d,(A.restore(m),prev)) == S.apply(prev,(A.restore(m),Range.every(~Matrix,~line,n,Matrix{d,m}))) : S.Test}:
  match n:
    case 0n: {==}
    case 1n++j:
      +x = U32.from_nat(j)
      +q = {Matrix{d,m} : Matrix}
      %Equal.sym(S.Test,inner(d,x,(A.restore(m),None{})),(A.restore(m),line(q,x)),inside(d,x,m,None{})) :
        {S.apply(prev,outer(j,d,S.left(_))) == S.apply(prev,(A.restore(m),Range.every(~Matrix,~line,n,q))) : S.Test}
      Equal.cong(S.Test,S.Test,v => S.apply(prev,v),outer(j,d,(A.restore(m),Some{line(q,x)})),
        (A.restore(m),Range.every(~Matrix,~line,n,q)),inspected(j,d,m,Some{line(q,x)}))

def Verified(+m: A.Snapshot) -> Data:
  Sigma<&2,&2,Nat,+n => Sigma<&2,&2,{n == 64n : Nat},_ => {all(n,m) == True{} : Bool}>>

def Correct(s: Path.Scheme, m: A.Snapshot) -> Data:
  match s:
    case Path.Officers{_,_}: Verified(m)
    case _: Unit

def correct(+n: Nat, +m: A.Snapshot, +x: U32, +y: U32, +eq: {n == 64n : Nat}, l: Range.inside(x), r: Range.inside(y),
    ok: {all(n,m) == True{} : Bool}) ->
    {cached(m,x,y) == number(x,y) : U32}:
  a = Range.take(~Matrix,~line,n,Matrix{n,m},x,eq,l,ok)
  Move.eq_u32(cached(m,x,y),number(x,y),Range.take(~Row,~valid,n,Row{m,x},y,eq,r,a))

def choose(on: Bool, m: A.Snapshot, +k: U32, x: U32, y: U32) -> U32:
  match on:
    case True{}: Path.row(cached(m,x,y),k)
    case False{}: Path.row(number(x,y),k)

def pair(m: A.Snapshot, +k: U32, r: U32, ordinary: Bool) -> U32:
  match ordinary:
    case True{}:
      +x = I.square(k,1n)
      +y = I.square(k,7n)
      choose(U32.is_lt(x,64) && U32.is_lt(y,64),m,k,x,y)
    case False{}: Path.reserved(I.reserve(k,r))

def entry(m: A.Snapshot, +k: U32) -> U32:
  +r = U32.shrn(k,25n)
  pair(m,k,r,U32.is_zero(r))

def location(s: Path.Scheme, m: A.Snapshot, i: U32) -> U32:
  match s:
    case Path.Officers{p,n}:
      +k = Path.representative(I.unpacked(n,i),I.ordered_pair(p))
      entry(m,k)
    case _: Path.location(s,i)

def chosen(+on: Bool, +m: A.Snapshot, +k: U32, +x: U32, +y: U32,
    +bounds: {U32.is_lt(x,64) && U32.is_lt(y,64) == on : Bool}, ok: Verified(m)) ->
    {choose(on,m,k,x,y) == Path.row(number(x,y),k) : U32}:
  match on:
    case True{}:
      (+n,proof) = ok
      (eq,test) = proof
      +l = U32.is_lt(x,64)
      +h = U32.is_lt(y,64)
      Equal.cong(U32,U32,v => Path.row(v,k),cached(m,x,y),number(x,y),correct(n,m,x,y,eq,K.and_left(l,h,bounds),K.and_right(l,h,bounds),test))
    case False{}: {==}

def paired(+m: A.Snapshot, +k: U32, +r: U32, +ordinary: Bool, ok: Verified(m)) ->
    {pair(m,k,r,ordinary) == Path.paired(k,r,ordinary) : U32}:
  match ordinary:
    case True{}:
      +x = I.square(k,1n)
      +y = I.square(k,7n)
      chosen(U32.is_lt(x,64) && U32.is_lt(y,64),m,k,x,y,{==},ok)
    case False{}: {==}

def located(+s: Path.Scheme, +m: A.Snapshot, +i: U32, ok: Correct(s,m)) ->
    {location(s,m,i) == Path.location(s,i) : U32}:
  match s:
    case Path.Officers{+p,+n}:
      +k = Path.representative(I.unpacked(n,i),I.ordered_pair(p))
      +r = U32.shrn(k,25n)
      paired(m,k,r,U32.is_zero(r),ok)
    case Path.Pawns{_}: {==}
    case Path.RookPawn{_}: {==}

def read(+k: U32, v: Array<U32> & U32) -> Array<U32> & P.Profile:
  (a,r) = v
  B.lookup(B.Pair{},Path.row(row(r),k),a)

def lookup(on: Bool, +k: U32, x: U32, y: U32, a: Array<U32>) -> Array<U32> & P.Profile:
  match on:
    case False{}: B.lookup(B.Pair{},Path.row(number(x,y),k),a)
    case True{}: read(k,a[address(x,y)])

def looked(+on: Bool, +m: A.Snapshot, +k: U32, +x: U32, +y: U32) ->
    {lookup(on,k,x,y,A.restore(m)) == (A.restore(m),S.value(B.Pair{},m,choose(on,m,k,x,y))) : Array<U32> & P.Profile}:
  match on:
    case False{}: S.lookup(B.Pair{},Path.row(number(x,y),k),m)
    case True{}:
      +i = address(x,y)
      %Equal.sym(Array<U32> & U32,Array.get(U32,A.restore(m),i),(A.restore(m),A.read(m,i)),A.exact(m,i)) :
        {read(k,_) == (A.restore(m),S.value(B.Pair{},m,Path.row(cached(m,x,y),k))) : Array<U32> & P.Profile}
      S.lookup(B.Pair{},Path.row(cached(m,x,y),k),m)

def query(+k: U32, r: U32, ordinary: Bool, a: Array<U32>) -> Array<U32> & P.Profile:
  match ordinary:
    case True{}:
      +x = I.square(k,1n)
      +y = I.square(k,7n)
      lookup(U32.is_lt(x,64) && U32.is_lt(y,64),k,x,y,a)
    case False{}: B.lookup(B.Pair{},Path.reserved(I.reserve(k,r)),a)

def queried(+k: U32, +r: U32, +ordinary: Bool, +m: A.Snapshot) ->
    {query(k,r,ordinary,A.restore(m)) == (A.restore(m),S.value(B.Pair{},m,pair(m,k,r,ordinary))) : Array<U32> & P.Profile}:
  match ordinary:
    case True{}:
      +x = I.square(k,1n)
      +y = I.square(k,7n)
      looked(U32.is_lt(x,64) && U32.is_lt(y,64),m,k,x,y)
    case False{}: S.lookup(B.Pair{},Path.reserved(I.reserve(k,r)),m)
