import Base
import ../laws/laws.bend as L
import ./wdl_trie.bend as T
import ./table_address.bend as A
import ./three_man_index.bend as I
import ./king_safety.bend as K
import ./kvk_move.bend as Move

def code(v: L.WDL) -> U32:
  match v:
    case L.Win{}: 1
    case L.Loss{}: 2
    case L.Draw{}: 0

def encode(n: Nat, +t: T.Table) -> U32:
  match n:
    case 0n: code(T.read(t, A.zero()))
    case 1n++j: U32.or(encode(j, T.child(False{}, t)), U32.shln(encode(j, T.child(True{}, t)), T.shift(j)))

def same_leaf(a: T.Table, b: T.Table) -> Bool:
  match a b:
    case T.Uniform{+v} T.Uniform{+w}: I.yes({v == w : L.WDL}, T.equal(v, w))
    case _ _: False{}

def leaf_exact(+a: T.Table, +b: T.Table, ok: {same_leaf(a, b) == True{} : Bool}) -> {a == b : T.Table}:
  match a b:
    case T.Uniform{+v} T.Uniform{+w}: Equal.cong(L.WDL, T.Table, x => T.Uniform{x}, v, w, I.witness({v == w : L.WDL}, T.equal(v, w), ok))
    case T.Uniform{_} T.Fork{_, _}: Empty.absurd({a == b : T.Table}, Move.absurd_bool(ok))
    case T.Uniform{_} T.Packed{_, _}: Empty.absurd({a == b : T.Table}, Move.absurd_bool(ok))
    case T.Fork{_, _} _: Empty.absurd({a == b : T.Table}, Move.absurd_bool(ok))
    case T.Packed{_, _} _: Empty.absurd({a == b : T.Table}, Move.absurd_bool(ok))
    case T.Uniform{_} T.Quad{_, _, _, _}: Empty.absurd({a == b : T.Table}, Move.absurd_bool(ok))
    case T.Uniform{_} T.Slab{_,_,_,_,_}: Empty.absurd({a == b : T.Table}, Move.absurd_bool(ok))
    case T.Quad{_, _, _, _} _: Empty.absurd({a == b : T.Table}, Move.absurd_bool(ok))
    case T.Slab{_,_,_,_,_} _: Empty.absurd({a == b : T.Table}, Move.absurd_bool(ok))

def agree(n: Nat, +a: T.Table, +b: T.Table) -> Bool:
  match n:
    case 0n: same_leaf(a, b)
    case 1n++j: agree(j, T.child(False{}, a), T.child(False{}, b)) && agree(j, T.child(True{}, a), T.child(True{}, b))

def agreed(-score: @+k:A.Key -> L.WDL, +n: Nat, +bit: A.Key, +prefix: A.Key, +a: T.Table, +b: T.Table,
    +yes: {agree(n, a, b) == True{} : Bool}, good: T.Good(score, n, bit, prefix, a)) -> T.Good(score, n, bit, prefix, b):
  match n:
    case 0n:
      %leaf_exact(a, b, yes) : T.Good(score, 0n, bit, prefix, _)
      good
    case 1n++j:
      (left, right) = good
      +lo = T.child(False{}, a)
      +x = T.child(False{}, b)
      +hi = T.child(True{}, a)
      +y = T.child(True{}, b)
      +l = agree(j, lo, x)
      +r = agree(j, hi, y)
      +next = A.double(bit)
      (agreed(score, j, next, prefix, lo, x, K.and_left(l, r, yes), left), agreed(score, j, next, A.combine(prefix, bit), hi, y, K.and_right(l, r, yes), right))

def choose(on: Bool, packed: T.Table, original: T.Table) -> T.Table:
  match on:
    case False{}: original
    case True{}: packed

def chosen(-score: @+k:A.Key -> L.WDL, +n: Nat, +bit: A.Key, +prefix: A.Key, +a: T.Table, +b: T.Table,
    +on: Bool, ok: {agree(n, a, b) == on : Bool}, good: T.Good(score, n, bit, prefix, a)) -> T.Good(score, n, bit, prefix, choose(on, b, a)):
  match on:
    case True{}: agreed(score, n, bit, prefix, a, b, ok, good)
    case False{}: good

def block(+t: T.Table) -> T.Table:
  +b = T.packed(4n, encode(4n, t))
  choose(agree(4n, t, b), b, t)

def block_good(-score: @+k:A.Key -> L.WDL, +bit: A.Key, +prefix: A.Key, +t: T.Table,
    good: T.Good(score, 4n, bit, prefix, t)) -> T.Good(score, 4n, bit, prefix, block(t)):
  +b = T.packed(4n, encode(4n, t))
  chosen(score, 4n, bit, prefix, t, b, agree(4n, t, b), {==}, good)

def compact(t: T.Table, n: Nat) -> T.Table:
  match t n:
    case T.Uniform{_} _: t
    case T.Packed{_, _} _: t
    case T.Quad{_, _, _, _} _: t
    case T.Slab{_,_,_,_,_} _: t
    case T.Fork{_, _} 0n: t
    case T.Fork{_, _} 1n: t
    case T.Fork{_, _} 2n: t
    case T.Fork{_, _} 3n: t
    case T.Fork{_, _} 4n: block(t)
    case T.Fork{l, r} 5n++j:
      T.join(compact(l, 4n+j), compact(r, 4n+j))

def valid(-score: @+k:A.Key -> L.WDL, +t: T.Table, +n: Nat, +bit: A.Key, +prefix: A.Key, good: T.Good(score, n, bit, prefix, t)) ->
    T.Good(score, n, bit, prefix, compact(t, n)):
  match t n:
    case T.Uniform{_} _: good
    case T.Packed{_, _} _: good
    case T.Quad{_, _, _, _} _: good
    case T.Slab{_,_,_,_,_} _: good
    case T.Fork{_, _} 0n: good
    case T.Fork{_, _} 1n: good
    case T.Fork{_, _} 2n: good
    case T.Fork{_, _} 3n: good
    case T.Fork{_, _} 4n: block_good(score, bit, prefix, t, good)
    case T.Fork{+l, +r} 5n++j:
      (a, b) = good
      +next = A.double(bit)
      +d = {4n+j : Nat}
      T.children(score, d, bit, prefix, compact(l, d), compact(r, d), valid(score, l, d, next, prefix, a), valid(score, r, d, next, A.combine(prefix, bit), b))
