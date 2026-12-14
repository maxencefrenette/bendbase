import Base
import ../laws/move_rules.bend as C
import ../laws/laws.bend as L
import ./four_man_graph.bend as D
import ./four_man_index.bend as I
import ./four_man_layers.bend as G
import ./four_man_sparse_edges.bend as Edges
import ./four_man_material.bend as M
import ./table_address.bend as A
import ./capture_tables.bend as Lower
import ./graph_profiles.bend as Q
import ./rank_array.bend as Ranks
import ./clock_profile.bend as P

type Work is Type:
  Work{masks: Array<U32>, extra: Array<List<&2, U32>>, counts: Array<U32>, labels: Array<U32>, wave: List<&2, U32>}

def start() -> Work:
  Work{Array.new(U32, 28n, 0), Array.new(List<&2, U32>, 25n, []), Array.new(U32, 25n, 0), Array.new(U32, 25n, 0), []}

def offset(field: U32) -> Nat: U32.to_nat((1 + 6 * field : U32))

def replace(+k: U32, +shift: Nat, s: U32) -> U32:
  U32.or(U32.and(k, U32.not(U32.shln(63, shift))), U32.shln(s, shift))

def order(+k: U32, need: Bool) -> U32:
  match need:
    case False{}: k
    case True{}: replace(replace(k, 13n, I.square(k, 19n)), 19n, I.square(k, 13n))

def canonical(+k: U32, sorted: Bool) -> U32:
  order(k, sorted && U32.is_lt(I.square(k, 19n), I.square(k, 13n)))

# With no pawns or castling rights, reflections and rotations preserve play.
# Orient the white king in one board octant for the distance proposal. The
# certificate still checks every address in the original orientation.
def triangle(+king: U32) -> Bool:
  U32.is_lt(C.rank(king), 4) && U32.is_le(C.file(king), C.rank(king))

def transform(+s: U32, mask: U32, swap: Bool) -> U32:
  +v = U32.xor(s, mask)
  C.choose(swap, U32.or(U32.shln(C.file(v), 3n), C.rank(v)), v)

def orient(keep: Bool, +k: U32, +wk: U32, sort: Bool) -> U32:
  match keep:
    case True{}: k
    case False{}:
      +mask = U32.or(C.choose(U32.is_ge(C.file(wk), 4), 7, 0), C.choose(U32.is_ge(C.rank(wk), 4), 56, 0))
      +reflected = U32.xor(wk, mask)
      +swap = U32.is_lt(C.rank(reflected), C.file(reflected))
      canonical(U32.or(U32.and(k, 1), U32.or(U32.shln(transform(wk, mask, swap), 1n),
        U32.or(U32.shln(transform(I.square(k, 7n), mask, swap), 7n), U32.or(U32.shln(transform(I.square(k, 13n), mask, swap), 13n),
          U32.shln(transform(I.square(k, 19n), mask, swap), 19n))))), sort)

def representative(+k: U32, sort: Bool) -> U32:
  +wk = I.square(k, 1n)
  orient(U32.is_ne(U32.shrn(k, 25n), 0) || triangle(wk), k, wk, sort)

def back(+child: U32, field: U32, from: U32, sorted: Bool) -> U32:
  canonical(replace(U32.xor(child, 1), offset(field), from), sorted)

# For an ordinary quiet move, all reverse moves of one man fit in 64 bits.
# Castling and changes of rights go through the sparse list.
type Link is Data:
  Origin{field: U32, square: U32}
  Exceptional{}

def reordered(+p: U32, +q: U32, sorted: Bool) -> Link:
  match sorted:
    case False{}: Exceptional{}
    case True{}:
      +x = I.square(p, 13n)
      +y = I.square(p, 19n)
      Bool.pick(Link, U32.is_eq(back(q, 3, x, True{}), p), Origin{3, x},
        Bool.pick(Link, U32.is_eq(back(q, 2, y, True{}), p), Origin{2, y}, Exceptional{}))

def field_of(d: U32) -> U32:
  +bit = U32.from_nat(U32.ctz(d))
  U32.div(U32.sub(bit, 1), 6)

def regular(ok: Bool, +p: U32, q: U32, sorted: Bool, +field: U32) -> Link:
  match ok:
    case True{}: Origin{field, I.square(p, offset(field))}
    case False{}: reordered(p, q, sorted)

def direction(+p: U32, +q: U32, sorted: Bool, +diff: U32) -> Link:
  +field = field_of(diff)
  mask = U32.shln(63, offset(field))
  regular(U32.is_lt(field, 4) && U32.is_eq(U32.and(diff, U32.not(mask)), 0), p, q, sorted, field)

def append_parent(+i: U32, k: U32, read: Array<List<&2, U32>> & List<&2, U32>) -> Array<List<&2, U32>>:
  (a, xs) = read
  Array.set(List<&2, U32>, a, i, k <> xs)

# Two distinct moves can reach the same representative. Preserve their
# multiplicity so both count toward a forced loss.
def duplicate(on: Bool, +index: U32, parent: U32, e: Array<List<&2, U32>>) -> Array<List<&2, U32>>:
  match on:
    case False{}: e
    case True{}: append_parent(index, parent, Array.get(List<&2, U32>, e, index))

def marked(i: U32, +bit: U32, index: U32, parent: U32, e: Array<List<&2, U32>>, c: Array<U32>, a: Array<U32>, q: List<&2, U32>, read: Array<U32> & U32) -> Work:
  (m, +old) = read
  Work{Array.set(U32, m, i, U32.or(old, bit)), duplicate(U32.is_ne(U32.and(old, bit), 0), index, parent, e), c, a, q}

def put_link(kind: Link, +parent: U32, +index: U32, w: Work) -> Work:
  match kind w:
    case Origin{field, +s} Work{m, e, c, a, q}:
      +i = U32.or(U32.shln(index, 3n), U32.or(U32.shl(field), U32.shrn(s, 5n)))
      marked(i, U32.shln(1, U32.to_nat(U32.and(s, 31))), index, parent, e, c, a, q, m[i])
    case Exceptional{} Work{m, e, c, a, q}:
      Work{m, append_parent(index, parent, Array.get(List<&2, U32>, e, index)), c, a, q}

def link(+compact: Bool, +sorted: Bool, +p: U32, stored: U32, w: Work) -> Work:
  +q = representative(I.expand_slot(compact, stored), sorted)
  put_link(direction(p, q, sorted, U32.xor(p, U32.xor(q, 1))), p, I.slot(q), w)

def label(+k: U32, code: U32, w: Work) -> Work:
  match w:
    case Work{m, e, c, a, q}: Work{m, e, c, Array.set(U32, a, I.slot(k), code), k <> q}

def seed(+k: U32, +n: U32, won: Bool, w: Work) -> Work:
  match n won:
    case _ True{}: label(k, 1, w)
    case 0 False{}: label(k, 2, w)
    case _ False{}:
      Work{m, e, c, a, q} = w
      Work{m, e, Array.set(U32, c, I.slot(k), n), a, q}

def edges(+compact: Bool, +sorted: Bool, +k: U32, xs: D.Edges, +n: U32, won: Bool, w: Work) -> Work:
  match xs:
    case D.End{}: seed(k, n, won, w)
    case D.Fixed{L.Loss{}, t}: edges(compact, sorted, k, t, n, True{}, w)
    case D.Fixed{L.Win{}, t}: edges(compact, sorted, k, t, n, won, w)
    case D.Fixed{L.Draw{}, t}: edges(compact, sorted, k, t, U32.inc(n), won, w)
    case D.Other{_, _, t}: edges(compact, sorted, k, t, U32.inc(n), won, w)
    case D.Wide{_, t}: edges(compact, sorted, k, t, U32.inc(n), won, w)
    case D.Indexed{a, t}: edges(compact, sorted, k, t, U32.inc(n), won, link(compact, sorted, k, a, w))
    case D.TwoKeys{a, b, t}: edges(compact, sorted, k, t, U32.add(n, 2), won, link(compact, sorted, k, b, link(compact, sorted, k, a, w)))
    case D.ThreeKeys{a, b, c, t}: edges(compact, sorted, k, t, U32.add(n, 3), won, link(compact, sorted, k, c, link(compact, sorted, k, b, link(compact, sorted, k, a, w))))
    case D.FourKeys{a, b, c, d, t}: edges(compact, sorted, k, t, U32.add(n, 4), won, link(compact, sorted, k, d, link(compact, sorted, k, c, link(compact, sorted, k, b, link(compact, sorted, k, a, w)))))

def index_graph(g: G.Graph, +compact: Bool, +sorted: Bool, +k: U32, +stride: U32, w: Work) -> Work:
  match g:
    case G.Outside{}: w
    case G.Vertex{False{}, False{}, _}: w
    case G.Vertex{False{}, True{}, _}: label(I.expand_slot(compact, k), 2, w)
    case G.Vertex{True{}, _, xs}: edges(compact, sorted, I.expand_slot(compact, k), xs, 0, False{}, w)
    case G.Partition{l, r}:
      +next = U32.shl(stride)
      index_graph(r, compact, sorted, U32.or(k, stride), next, index_graph(l, compact, sorted, k, next, w))

def vertex(on: Bool, +s: D.Layout, cache: Lower.Cache, +k: A.Key) -> G.Graph:
  match on:
    case False{}: G.Outside{}
    case True{}: G.vertex(s, cache, k, Edges.enabled(s, k))

def tile_graph(n: Nat, +bit: U32, +stored: U32, +s: D.Layout, +cache: Lower.Cache) -> G.Graph:
  match n:
    case 0n:
      +k = A.small(stored)
      +raw = D.frame(s, k)
      vertex(U32.is_ne(U32.shrn(raw, 25n), 0) || triangle(I.square(raw, 1n)), s, cache, k)
    case 1n++j:
      +next = U32.shl(bit)
      l r = tile_graph(j, next, stored, s, cache) tile_graph(j, next, U32.or(stored, bit), s, cache)
      G.partition(l, r)

def tile(+compact: Bool, +s: D.Layout, +cache: Lower.Cache, +sort: Bool, +k: U32, w: Work) -> Work:
  index_graph(tile_graph(13n, 1, k, s, cache), compact, sort, k, 1, w)

# The officer squares, unlike the king squares, are fixed throughout a tile.
# Only rook corners can admit any of the four rights.
def corner_bits(piece: M.Piece, +w: Bool, s: U32) -> U32:
  I.rook_right(piece, w, C.choose(w, 4, 60), s)

def rights(+p: M.Pairing, +w: Bool, +k: U32) -> U32:
  match p:
    case M.Together{a, b}: U32.or(corner_bits(a, w, I.square(k, 13n)), corner_bits(b, w, I.square(k, 19n)))
    case M.Apart{a, b}: U32.or(corner_bits(a, w, I.square(k, 13n)), corner_bits(b, Bool.not(w), I.square(k, 19n)))

def right_tiles(fuel: Nat, +compact: Bool, +bits: U32, mask: U32, +s: D.Layout, +cache: Lower.Cache, +sort: Bool, +k: U32, w: Work) -> Work:
  match fuel mask:
    case 0n _: w
    case _ 0: tile(compact, s, cache, sort, k, w)
    case 1n+n +r:
      right_tiles(n, compact, bits, U32.and(U32.sub(r, 1), bits), s, cache, sort, k, tile(compact, s, cache, sort, U32.or(k, U32.shln(r, 25n)), w))

def maybe_tile(on: Bool, +compact: Bool, +s: D.Layout, +p: M.Pairing, +w: Bool, +flags: Bool, +sort: Bool, +k: U32, cache: Lower.Cache, work: Work) -> Work:
  match on:
    case False{}: work
    case True{}:
      +bits = Bool.pick(U32, flags, rights(p, w, k), 0)
      right_tiles(16n, compact, bits, bits, s, cache, sort, k, work)

def build(n: Nat, +compact: Bool, +skip_sorted: Bool, +i: U32, +s: D.Layout, +pair: M.Pairing, +owner: Bool, +flags: Bool, +sort: Bool, +cache: Lower.Cache, work: Work) -> Work:
  match n:
    case 0n: work
    case 1n+j:
      +x = U32.and(i, 63)
      +y = U32.shrn(i, 6n)
      on = U32.is_ne(x, y) && (Bool.not(skip_sorted) || U32.is_lt(x, y))
      build(j, compact, skip_sorted, U32.inc(i), s, pair, owner, flags, sort, cache, maybe_tile(on, compact, s, pair, owner, flags, sort, U32.shln(i, 13n), cache, work))

def last(+k: U32, code: U32, n: U32, w: Work) -> Work:
  match n:
    case 0: label(k, code, w)
    case _: w

def decrement(+k: U32, next: U32, +index: U32, m: Array<U32>, e: Array<List<&2, U32>>, a: Array<U32>, q: List<&2, U32>, read: Array<U32> & U32) -> Work:
  (b, n) = read
  +left = U32.sub(n, 1)
  last(k, next, left, Work{m, e, Array.set(U32, b, index, left), a, q})

def visit(+k: U32, next: U32, lost: Bool, +index: U32, old: U32, w: Work) -> Work:
  match lost old:
    case True{} 0: label(k, next, w)
    case False{} 0:
      Work{m, e, c, a, q} = w
      decrement(k, next, index, m, e, a, q, c[index])
    case _ _: w

def discover(+k: U32, +next: U32, lost: Bool, +index: U32, m: Array<U32>, e: Array<List<&2, U32>>, c: Array<U32>, q: List<&2, U32>, read: Array<U32> & U32) -> Work:
  (a, old) = read
  visit(k, next, lost, index, old, Work{m, e, c, a, q})

def parent(+k: U32, next: U32, lost: Bool, w: Work) -> Work:
  match w:
    case Work{m, e, c, a, q}:
      +i = I.slot(k)
      discover(k, next, lost, i, m, e, c, q, Array.get(U32, a, i))

def list_parents(xs: List<&2, U32>, +next: U32, +lost: Bool, w: Work) -> Work:
  match xs:
    case Nil{}: w
    case k <> rest: list_parents(rest, next, lost, parent(k, next, lost, w))

def bits(fuel: Nat, mask: U32, +field: U32, +base: U32, +child: U32, +sort: Bool, +next: U32, +lost: Bool, w: Work) -> Work:
  match fuel mask:
    case 0n _: w
    case _ 0: w
    case 1n+n +m:
      from = U32.add(base, U32.from_nat(U32.ctz(m)))
      bits(n, U32.and(m, U32.sub(m, 1)), field, base, child, sort, next, lost, parent(back(child, field, from, sort), next, lost, w))

def origins(+i: U32, k: U32, sort: Bool, next: U32, lost: Bool, e: Array<List<&2, U32>>, c: Array<U32>, a: Array<U32>, q: List<&2, U32>, read: Array<U32> & U32) -> Work:
  (b, mask) = read
  base = U32.shln(U32.and(i, 1), 5n)
  bits(32n, mask, U32.shr(i), base, k, sort, next, lost, Work{b, e, c, a, q})

def masks(n: Nat, +i: U32, +index: U32, +k: U32, +sort: Bool, +next: U32, +lost: Bool, w: Work) -> Work:
  match n:
    case 0n: w
    case 1n+j:
      Work{m, e, c, a, q} = w
      masks(j, U32.inc(i), index, k, sort, next, lost, origins(i, k, sort, next, lost, e, c, a, q, m[U32.or(index, i)]))

def specials(i: U32, +next: U32, +lost: Bool, m: Array<U32>, c: Array<U32>, a: Array<U32>, q: List<&2, U32>, read: Array<List<&2, U32>> & List<&2, U32>) -> Work:
  (e, xs) = read
  list_parents(xs, next, lost, Work{m, e, c, a, q})

def expand(+i: U32, k: U32, +won: U32, sort: Bool, m: Array<U32>, e: Array<List<&2, U32>>, c: Array<U32>, q: List<&2, U32>, read: Array<U32> & U32) -> Work:
  (a, code) = read
  +lost = U32.is_eq(U32.and(code, 1), 0)
  +next = Bool.pick(U32, lost, won, U32.inc(won))
  extended = specials(i, next, lost, m, c, a, q, Array.get(List<&2, U32>, e, i))
  masks(8n, 0, U32.shln(i, 3n), k, sort, next, lost, extended)

def wave(xs: List<&2, U32>, +won: U32, +sort: Bool, w: Work) -> Work:
  match xs:
    case Nil{}: w
    case +k <> rest:
      Work{m, e, c, a, q} = w
      +i = I.slot(k)
      wave(rest, won, sort, expand(i, k, won, sort, m, e, c, q, a[i]))

def solve(fuel: Nat, +won: U32, +sort: Bool, w: Work) -> Array<U32>:
  match fuel w:
    case 0n Work{_, _, _, a, _}: a
    case 1n+_ Work{_, _, _, a, Nil{}}: a
    case 1n+n Work{m, e, c, a, k <> rest}:
      solve(n, U32.add(won, 2), sort, wave(k <> rest, won, sort, Work{m, e, c, a, []}))

def leaf(on: Bool, k: U32, a: Array<U32>) -> Array<U32> & Q.Ranks:
  match on:
    case False{}: (a, Q.Rank{P.Drawn{}})
    case True{}:
      Ranks.rank(a[k])

def freeze(n: Nat, +bit: U32, +k: U32, +s: D.Layout, +sort: Bool, a: Array<U32>) -> Array<U32> & Q.Ranks:
  match n:
    case 0n: leaf(D.candidates(s, A.small(k)), I.slot(representative(D.frame(s, A.small(k)), sort)), a)
    case 1n++d:
      +next = U32.shl(bit)
      Ranks.then_right(freeze(d, next, k, s, sort, a), b => l => Ranks.joined(l, freeze(d, next, U32.or(k, bit), s, sort, b)))

def collect(+w: Nat, +p: M.Pairing, +owner: Bool, cache: Lower.Cache) -> Q.Ranks:
  +s = {D.Layout{p, owner, w} : D.Layout}
  +sort = I.ordered_pair(p)
  +compact = Nat.is_eq(w, 25n)
  skip_sorted = sort && Bool.not(compact && M.has_rook(p))
  work = build(4096n, compact, skip_sorted, 0, s, p, owner || I.flipped(owner, w), Nat.is_eq(w, 29n), sort, cache, start())
  Ranks.finish(freeze(w, 1, 0, s, sort, solve(1024n, 3, sort, work)))

# Matching the width keeps the tiled queue unevaluated during symbolic proofs.
def proposal(w: Nat, p: M.Pairing, owner: Bool, cache: Lower.Cache) -> Q.Ranks:
  match w:
    case 0n: Q.Rank{P.Drawn{}}
    case 1n+n: collect(1n+n, p, owner, cache)
