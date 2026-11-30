import Base
import ./table_address.bend as Addr
import ../laws/laws.bend as L
import ./table_layout.bend as I
import ./pawn_cache.bend as B
import ./pawn_layers.bend as S
import ./four_man_layers.bend as Graph
import ./king_safety.bend as K
import ./wdl_trie.bend as T

# For large material classes, build and consume each
# vertex in the same sweep so its edge list is freed after scoring the slot.
# Only the previous and current compressed WDL planes span a whole class.
def sweep(n: Nat, +bit: Addr.Key, +prefix: Addr.Key, +w: Nat, +s: I.Layout, +ep: U32, +cache: B.Stock, +h: Nat, +prev: T.Table) -> T.Table:
  match n:
    case 0n: S.sweep(h, prev, S.vertex(w, s, ep, cache, prefix, I.enabled(s, prefix)))
    case 1n++d:
      +next = Addr.double(bit)
      a b = sweep(d, next, prefix, w, s, ep, cache, h, prev) sweep(d, next, Addr.combine(prefix, bit), w, s, ep, cache, h, prev)
      T.join(a, b)

def layers(n: Nat, +h: Nat, +w: Nat, +s: I.Layout, +cache: B.Stock) -> T.Table:
  match n:
    case 0n: T.Uniform{L.Draw{}}
    case 1n+f: sweep(w, Addr.one(), Addr.zero(), w, s, 64, cache, h, layers(f, 1n+h, w, s, cache))

def swept(+n: Nat, +bit: Addr.Key, +prefix: Addr.Key, +w: Nat, +s: I.Layout, +ep: U32, +cache: B.Stock, +h: Nat, +prev: T.Table,
          +under: {Nat.is_lt(h, 100n) == True{} : Bool}, +valid: B.Valid(w, s, 64, 1n+h, prev), +good: B.Sound(cache)) ->
    T.Good(B.slot(s, ep, h), n, bit, prefix, sweep(n, bit, prefix, w, s, ep, cache, h, prev)):
  match n:
    case 0n: S.vertex_correct(I.enabled(s, prefix), w, s, ep, cache, prefix, h, prev, {==}, under, valid, good)
    case 1n++d:
      +next = Addr.double(bit)
      +right = Addr.combine(prefix, bit)
      T.children(B.slot(s, ep, h), d, bit, prefix, sweep(d, next, prefix, w, s, ep, cache, h, prev), sweep(d, next, right, w, s, ep, cache, h, prev),
        swept(d, next, prefix, w, s, ep, cache, h, prev, under, valid, good), swept(d, next, right, w, s, ep, cache, h, prev, under, valid, good))

def iterated(+n: Nat, +h: Nat, +w: Nat, +s: I.Layout, +cache: B.Stock,
             +fits: {S.horizon(n, h) == True{} : Bool}, +good: B.Sound(cache)) -> B.Valid(w, s, 64, h, layers(n, h, w, s, cache)):
  match n:
    case 0n: S.cutoff(w, Addr.one(), Addr.zero(), s, h, Graph.not_true(Nat.is_lt(h, 100n), fits))
    case 1n++f:
      below = K.and_left(Nat.is_lt(h, 100n), S.horizon(f, 1n+h), fits)
      tail = K.and_right(Nat.is_lt(h, 100n), S.horizon(f, 1n+h), fits)
      swept(w, Addr.one(), Addr.zero(), w, s, 64, cache, h, layers(f, 1n+h, w, s, cache), below, iterated(f, 1n+h, w, s, cache, tail, good), good)

# A slice with at most one mobile officer can keep its quiet-move graph
# across all 99 clock layers. Larger slices use the streaming sweep above.
def previous(reuse: Bool, +w: Nat, s: I.Layout, cache: B.Stock) -> T.Table:
  match reuse:
    case True{}: S.layers(99n, 1n, S.graph(w, Addr.one(), Addr.zero(), w, s, 64, cache))
    case False{}: layers(99n, 1n, w, s, cache)

def previous_good(+reuse: Bool, +w: Nat, +s: I.Layout, +cache: B.Stock, good: B.Sound(cache)) ->
    B.Valid(w, s, 64, 1n, previous(reuse, w, s, cache)):
  match reuse:
    case True{}: S.iterated(99n, 1n, w, s, cache, {==}, good)
    case False{}: iterated(99n, 1n, w, s, cache, {==}, good)
