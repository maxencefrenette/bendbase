import Base
import ./table_address.bend as Addr
import ../laws/laws.bend as L
import ./table_layout.bend as I
import ./pawn_cache.bend as B
import ./pawn_layers.bend as S
import ./four_man_layers.bend as G
import ./wdl_trie.bend as T

# For large material classes, build and consume each
# vertex in the same sweep so its edge list is freed after scoring the slot.
# Only the previous and current compressed WDL planes span a whole class.
def sweep(n: Nat, +bit: Addr.Key, +prefix: Addr.Key, +w: Nat, +s: I.Layout, +ep: U32, +cache: B.Stock, +h: Nat, +prev: T.Table) -> T.Table:
  match n:
    case 0n: S.sweep(h, prev, S.vertex(True{}, w, s, ep, cache, prefix, S.enabled(s, prefix)))
    case 1n++d:
      +next = Addr.double(bit)
      a b = sweep(d, next, prefix, w, s, ep, cache, h, prev) sweep(d, next, Addr.combine(prefix, bit), w, s, ep, cache, h, prev)
      T.join(a, b)

def layers(n: Nat, +h: Nat, +w: Nat, +s: I.Layout, +cache: B.Stock) -> T.Table:
  match n:
    case 0n: T.Uniform{L.Draw{}}
    case 1n+f: sweep(w, Addr.one(), Addr.zero(), w, s, 64, cache, h, layers(f, 1n+h, w, s, cache))

# Streaming fuses graph construction and scoring. Both strategies visit the
# same leaves and join the same subtrees for any preceding clock layer.
def same_sweep(+n: Nat, +bit: Addr.Key, +prefix: Addr.Key, +w: Nat, +s: I.Layout, +ep: U32, +cache: B.Stock, +h: Nat, +prev: T.Table) ->
    {S.sweep(h, prev, S.graph(S.always(), n, bit, prefix, w, s, ep, cache)) == sweep(n, bit, prefix, w, s, ep, cache, h, prev) : T.Table}:
  match n:
    case 0n:
      Equal.cong(G.Graph, T.Table, g => S.sweep(h, prev, g), S.graph(S.always(), 0n, bit, prefix, w, s, ep, cache),
        S.vertex(True{}, w, s, ep, cache, prefix, S.enabled(s, prefix)), S.singleton(S.always(), bit, prefix, w, s, ep, cache))
    case 1n++d:
      +next = Addr.double(bit)
      +right = Addr.combine(prefix, bit)
      +graph = S.graph(S.always(), 1n+d, bit, prefix, w, s, ep, cache)
      %same_sweep(d, next, prefix, w, s, ep, cache, h, prev) :
        {S.sweep(h, prev, graph) == T.join(_, sweep(d, next, right, w, s, ep, cache, h, prev)) : T.Table}
      %same_sweep(d, next, right, w, s, ep, cache, h, prev) :
        {S.sweep(h, prev, graph) == T.join(S.sweep(h, prev, S.graph(S.always(), d, next, prefix, w, s, ep, cache)), _) : T.Table}
      S.partition_sweep(h, prev, S.graph(S.always(), d, next, prefix, w, s, ep, cache), S.graph(S.always(), d, next, right, w, s, ep, cache))

def swept(+n: Nat, +bit: Addr.Key, +prefix: Addr.Key, +w: Nat, +s: I.Layout, +ep: U32, +cache: B.Stock, +h: Nat, +prev: T.Table,
          under: {Nat.is_lt(h, 100n) == True{} : Bool}, valid: B.Valid(w, s, 64, 1n+h, prev), good: B.Sound(cache)) ->
    T.Good(B.slot(s, ep, h), n, bit, prefix, sweep(n, bit, prefix, w, s, ep, cache, h, prev)):
  %same_sweep(n, bit, prefix, w, s, ep, cache, h, prev) : T.Good(B.slot(s, ep, h), n, bit, prefix, _)
  S.swept(n, S.always(), bit, prefix, w, s, ep, cache, h, prev, under, valid, good)

def same_layers(+n: Nat, +h: Nat, +w: Nat, +s: I.Layout, +cache: B.Stock) ->
    {S.layers(n, h, S.graph(S.always(), w, Addr.one(), Addr.zero(), w, s, 64, cache)) == layers(n, h, w, s, cache) : T.Table}:
  match n:
    case 0n: {==}
    case 1n++f:
      +g = S.graph(S.always(), w, Addr.one(), Addr.zero(), w, s, 64, cache)
      +prev = S.layers(f, 1n+h, g)
      %same_layers(f, 1n+h, w, s, cache) : {S.sweep(h, prev, g) == sweep(w, Addr.one(), Addr.zero(), w, s, 64, cache, h, _) : T.Table}
      same_sweep(w, Addr.one(), Addr.zero(), w, s, 64, cache, h, prev)

def iterated(+n: Nat, +h: Nat, +w: Nat, +s: I.Layout, +cache: B.Stock,
             fits: {S.horizon(n, h) == True{} : Bool}, good: B.Sound(cache)) -> B.Valid(w, s, 64, h, layers(n, h, w, s, cache)):
  %same_layers(n, h, w, s, cache) : B.Valid(w, s, 64, h, _)
  S.iterated(S.always(), n, h, w, s, cache, fits, good)
