import Base
import ../laws/laws.bend as L
import ./king_safety.bend as K
import ./wave_map.bend as Map
import ./kvk_move.bend as Move
import ./address_bits.bend as Bits
import ./wdl_trie.bend as T
import ./table_address.bend as A
import ./three_man_index.bend as Index

# Clip a one-word key to the address width in a single AND. The generic
# trie traversal remains available for larger material and partial trees.
def initial(n: Nat, k: A.Key) -> A.Key: T.address(n, A.one(), A.zero(), k)

def fixed(twenty_five: Bool, nineteen: Bool, thirteen: Bool, n: Nat, k: U32) -> A.Key:
  match twenty_five nineteen thirteen:
    case True{} _ _: A.small(U32.and(33554431, k))
    case False{} True{} _: A.small(U32.and(524287, k))
    case False{} False{} True{}: A.small(U32.and(8191, k))
    case False{} False{} False{}: initial(n, A.small(k))

def address(+n: Nat, k: U32) -> A.Key:
  fixed(Nat.is_eq(25n, n), Nat.is_eq(19n, n), Nat.is_eq(13n, n), n, k)

def select(small: Bool, n: Nat, +j: U32, hi: U32, top: U32) -> A.Key:
  match small:
    case True{}: address(n, j)
    case False{}: initial(n, A.Words{j, hi, top})

def clip(n: Nat, k: A.Key) -> A.Key:
  match k:
    case A.Words{j, +hi, +top}: select(U32.is_eq(hi, 0) && U32.is_eq(top, 0), n, j, hi, top)

def same(+i: Nat, +n: Nat, +k: U32, ok: {Nat.is_eq(i, n) == True{} : Bool}, fits: {Bits.fits(i) == True{} : Bool}) ->
    {A.small(U32.and(Bits.mask(i), k)) == initial(n, A.small(k)) : A.Key}:
  %Index.clocks_agree(i, n, ok) : {A.small(U32.and(Bits.mask(i), k)) == initial(_, A.small(k)) : A.Key}
  Equal.sym(A.Key, Bits.initial(i, k), A.small(U32.and(Bits.mask(i), k)), Bits.exact(i, k, fits))

def width(+a: Bool, +b: Bool, +c: Bool, +n: Nat, +k: U32,
          x: {Nat.is_eq(25n, n) == a : Bool}, y: {Nat.is_eq(19n, n) == b : Bool}, z: {Nat.is_eq(13n, n) == c : Bool}) ->
    {fixed(a, b, c, n, k) == initial(n, A.small(k)) : A.Key}:
  match a b c:
    case True{} _ _: same(25n, n, k, x, {==})
    case False{} True{} _: same(19n, n, k, y, {==})
    case False{} False{} True{}: same(13n, n, k, z, {==})
    case False{} False{} False{}: {==}

def exact(+n: Nat, +j: U32) -> {address(n, j) == T.address(n, A.one(), A.zero(), A.small(j)) : A.Key}:
  width(Nat.is_eq(25n, n), Nat.is_eq(19n, n), Nat.is_eq(13n, n), n, j, {==}, {==}, {==})

def selected(+a: Bool, +b: Bool, +n: Nat, +j: U32, +hi: U32, +top: U32, x: {U32.is_eq(hi, 0) == a : Bool}, y: {U32.is_eq(top, 0) == b : Bool}) ->
    {select(a && b, n, j, hi, top) == initial(n, A.Words{j, hi, top}) : A.Key}:
  match a b:
    case True{} True{}:
      %Equal.sym(U32, hi, 0, Move.eq_u32(hi, 0, x)) : {address(n, j) == initial(n, A.Words{j, _, top}) : A.Key}
      %Equal.sym(U32, top, 0, Move.eq_u32(top, 0, y)) : {address(n, j) == initial(n, A.Words{j, 0, _}) : A.Key}
      exact(n, j)
    case True{} False{}: {==}
    case False{} _: {==}

def clipped(+n: Nat, +k: A.Key) -> {clip(n, k) == initial(n, k) : A.Key}:
  match k:
    case A.Words{+j, +hi, +top}: selected(U32.is_eq(hi, 0), U32.is_eq(top, 0), n, j, hi, top, {==}, {==})

# A fresh slab starts at the root, so a probe only needs a mask.
# Keep the full address calculation for descendants of a slab.
def small(k: A.Key, x: U32) -> Bool:
  match k:
    case A.Words{a,b,c}: U32.is_eq(a,x) && (U32.is_eq(b,0) && U32.is_eq(c,0))

def identified(+k: A.Key, +x: U32, +ok: {small(k,x) == True{} : Bool}) ->
    {k == A.small(x) : A.Key}:
  match k:
    case A.Words{+a,+b,+c}:
      +l = U32.is_eq(a,x)
      +h = U32.is_eq(b,0)
      +t = U32.is_eq(c,0)
      +p = K.and_right(l,h && t,ok)
      Bits.words(a,b,c,x,0,0,Move.eq_u32(a,x,K.and_left(l,h && t,ok)),
        Move.eq_u32(b,0,K.and_left(h,t,p)),Move.eq_u32(c,0,K.and_right(h,t,p)))

def locate(root: Bool, n: Nat, b: A.Key, p: A.Key, k: A.Key) -> A.Key:
  match root:
    case True{}: clip(n,k)
    case False{}: T.address(n,b,p,k)

def located(+root: Bool, +n: Nat, +b: A.Key, +p: A.Key, +k: A.Key, +ok: {small(b,1) && small(p,0) == root : Bool}) ->
    {locate(root,n,b,p,k) == T.address(n,b,p,k) : A.Key}:
  match root:
    case False{}: {==}
    case True{}:
      %Equal.sym(A.Key,b,A.one(),identified(b,1,K.and_left(small(b,1),small(p,0),ok))) :
        {clip(n,k) == T.address(n,_,p,k) : A.Key}
      %Equal.sym(A.Key,p,A.zero(),identified(p,0,K.and_right(small(b,1),small(p,0),ok))) :
        {clip(n,k) == T.address(n,A.one(),_,k) : A.Key}
      clipped(n,k)

def read(t: T.Table, k: A.Key) -> L.WDL:
  match t:
    case T.Slab{n,+b,+p,s,m}: Map.score(s,m,A.low(locate(small(b,1) && small(p,0),1n+n,b,p,k)))
    case x: T.read(x,k)

def read_exact(+t: T.Table, +k: A.Key) -> {read(t,k) == T.read(t,k) : L.WDL}:
  match t:
    case T.Slab{+n,+b,+p,+s,+m}:
      +root = small(b,1) && small(p,0)
      Equal.cong(A.Key,L.WDL,a => Map.score(s,m,A.low(a)),locate(root,1n+n,b,p,k),T.address(1n+n,b,p,k),
        located(root,1n+n,b,p,k,{==}))
    case T.Uniform{_}: {==}
    case T.Fork{_,_}: {==}
    case T.Packed{_,_}: {==}
    case T.Quad{_,_,_,_}: {==}
