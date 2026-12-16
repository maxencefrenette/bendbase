import Base
import ../laws/laws.bend as L
import ./three_man_index.bend as I
import ./array_image.bend as A
import ./wave_geometry.bend as G
import ./wave_index.bend as W
import ./wave_page.bend as B
import ./wave_seal.bend as Seal
import ./clock_profile.bend as P
import ./table_address.bend as Key
import ./address_bits.bend as Bits
import ./small_address.bend as Short
import ./wdl_trie.bend as T

# The temporary view exists only in proofs of the clock recurrence.
type View is Data:
  Scores{page: B.Page}
  Layer{remaining: Nat, image: A.Snapshot}

def short(+n: Nat, k: U32, twenty: Bool) -> U32:
  match twenty:
    case True{}: U32.and(1048575,k)
    case False{}: Key.low(Bits.initial(n,k))

def clip(+n: Nat, k: U32) -> U32: short(n,k,Nat.is_eq(20n,n))

def masked(+n: Nat, +k: U32, +on: Bool, yes: {Nat.is_eq(20n,n) == on : Bool}) ->
    {short(n,k,on) == Key.low(Bits.initial(n,k)) : U32}:
  match on:
    case False{}: {==}
    case True{}: Equal.cong(Key.Key,U32,Key.low,Key.small(U32.and(1048575,k)),Bits.initial(n,k),
      Short.same(20n,n,k,yes,{==}))

def clipped(+n: Nat, +k: U32) -> {clip(n,k) == Key.low(T.address(n,Key.one(),Key.zero(),Key.small(k))) : U32}:
  masked(n,k,Nat.is_eq(20n,n),{==})

def key(castle: Bool, +k: U32) -> U32:
  U32.or(k, U32.shln(G.choose(castle,I.rook_right(k),0),20n))

def turn(k: U32) -> Bool: U32.is_ne(I.rights(k),0)

def address(n: Nat, prefix: U32, +k: U32) -> U32: key(turn(k),U32.or(prefix,clip(n,k)))

def white(+a: U32, +b: U32, +x: U32, w: U32, +castle: Bool) -> U32:
  +r = G.choose(U32.is_zero(x),1,2)
  W.address(7n,G.choose(castle,r,a),G.choose(castle,r,b),G.choose(castle,b,x),64,w)

def slot(+k: U32) -> U32:
  +a = U32.and(k,63)
  +b = U32.and(U32.shrn(k,6n),63)
  +x = U32.and(U32.shrn(k,12n),63)
  +owner = I.bit(k,262144)
  +m = G.choose(owner,0,56)
  white(U32.xor(m,G.choose(owner,a,b)),U32.xor(m,G.choose(owner,b,a)),U32.xor(m,x),
    G.choose(Bool.xor(owner,I.bit(k,524288)),0,1),turn(k))

def distinct(+k: U32) -> Bool:
  +a = U32.and(k,63)
  +b = U32.and(U32.shrn(k,6n),63)
  +x = U32.and(U32.shrn(k,12n),63)
  U32.is_ne(a,b) && U32.is_ne(a,x) && U32.is_ne(b,x)

def available(+castle: Bool, +k: U32) -> Bool:
  distinct(k) && (Bool.not(castle) || turn(k))

def present(v: View, k: U32) -> Bool:
  match v:
    case Scores{t}: U32.is_ne(B.raw(B.Mobile{},t,slot(k)),3)
    case Layer{_, m}: U32.is_ne(Seal.raw(B.Mobile{},m,slot(k)),0)

def value(v: View, k: U32) -> L.WDL:
  match v:
    case Scores{t}: B.read(B.Mobile{},t,slot(k))
    case Layer{n,m}: P.value(n,Seal.value(B.Mobile{},m,slot(k)))
