import Base
import ./move_targets.bend as Targets
import ../laws/move_rules.bend as C
import ./retrograde_links.bend as Links
import ./four_man_graph.bend as D
import ./four_man_index.bend as I
import ./four_man_layers.bend as G
import ./four_man_material.bend as M
import ./table_address.bend as A
import ./capture_tables.bend as Lower
import ./graph_profiles.bend as Q
import ./rank_array.bend as Ranks
import ./clock_profile.bend as P
import ./retrograde_masks.bend as Mask

# The representative king lies in the 4 x 4 quarter board, so its file
# and rank need two bits each. The b1 code is outside the triangle and
# stores castling slots: the two equal six-bit tags need only one copy.
def compact_index(+k: U32, +rights: U32) -> U32:
  match rights:
    case 0: U32.or(U32.and(k, 7), U32.or(U32.and(U32.shr(k), 24), U32.shln(U32.shrn(k, 7n), 5n)))
    case _:
      +key = I.reserve(k, rights)
      U32.or(U32.or(U32.and(key, 1), 2), U32.shln(U32.shrn(key, 7n), 5n))

# The graph fixes both kings first. Keep its 4096 officer placements
# contiguous during edge indexing, retrograde propagation and expansion.
def index(+k: U32) -> U32:
  +v = compact_index(k, U32.shrn(k, 25n))
  U32.or(U32.shln(U32.and(v, 1), 22n), U32.or(U32.shln(U32.and(v, 2046), 11n), U32.shrn(v, 11n)))

# With no pawns or castling rights, reflections and rotations preserve play.
# Orient the white king in one board octant for the distance proposal. The
# checker validates each reuse against the decoded placements.
# A king on the long diagonal leaves one reflection undecided. The
# other king breaks that tie, so only one of the two regions is solved.
def transpose(+white: U32, +black: U32) -> Bool:
  U32.is_lt(C.rank(white), C.file(white)) ||
    (U32.is_eq(C.rank(white), C.file(white)) && U32.is_lt(C.rank(black), C.file(black)))

def triangle(+white: U32, black: U32) -> Bool:
  U32.is_lt(C.rank(white), 4) && Bool.not(transpose(white, black))

def reflection(+wk: U32) -> U32:
  U32.or(C.choose(U32.is_ge(C.file(wk), 4), 7, 0), C.choose(U32.is_ge(C.rank(wk), 4), 56, 0))

def swap_axes(+wk: U32, bk: U32, +mask: U32) -> Bool:
  transpose(U32.xor(wk, mask), U32.xor(bk, mask))

# Each square has a three-bit file and rank. Repeat the same reflection
# in all four six-bit fields before optionally exchanging files and ranks.
def transform(+k: U32, mask: U32, swap: Bool) -> U32:
  +fields = {532610 : U32}  # 1 at each field start (bits 1, 7, 13, 19)
  +files = U32.mul(7, fields)
  +v = U32.xor(k, U32.mul(mask, fields))
  +other = U32.or(U32.shln(U32.and(v, files), 3n), U32.and(U32.shrn(v, 3n), files))
  C.choose(swap, U32.or(U32.and(v, 1), other), v)

def orient(keep: Bool, +k: U32, +wk: U32, bk: U32, sort: Bool) -> U32:
  match keep:
    case True{}: k
    case False{}:
      +mask = reflection(wk)
      Mask.canonical(transform(k, mask, swap_axes(wk, bk, mask)), sort)

def representative(+k: U32, sort: Bool) -> U32:
  +wk = I.square(k, 1n)
  +bk = I.square(k, 7n)
  orient(U32.is_ne(U32.shrn(k, 25n), 0) || triangle(wk, bk), k, wk, bk, sort)

def link(+compact: Bool, +sorted: Bool, +p: U32, stored: U32, w: Mask.Work) -> Mask.Work:
  +q = representative(I.expand_slot(compact, stored), sorted)
  Mask.put_link(Mask.direction(p, q, sorted, U32.xor(p, U32.xor(q, 1))), p, index(q), w)

def index_graph(g: G.Graph, compact: Bool, sorted: Bool, k: U32, bit: U32, w: Mask.Work) -> Mask.Work:
  Links.index_graph(~index, ~link, g, compact, sorted, k, bit, w)

# The turn and both kings occupy the first thirteen levels of the trie.
# For a full 25-bit table this fixes whether a region contains direct
# equations, so most branches can stop before enumerating the officers.
def direct(+s: D.Layout, +k: A.Key) -> Bool:
  +raw = D.frame(s, k)
  triangle(I.square(raw, 1n), I.square(raw, 7n)) || U32.is_ne(U32.shrn(raw, 25n), 0) || Bool.not(D.candidates(s, k))

def skip(+n: Nat, +k: A.Key) -> Bool:
  +j = A.low(k)
  +w = I.square(j, 1n)
  Nat.is_eq(n, 12n) && Bool.not(triangle(w, I.square(j, 7n))) && U32.is_ne(w, I.square(j, 7n))

def build(book: Targets.Table, omit: Bool, n: Nat, bit: A.Key, k: A.Key, s: D.Layout, cache: Lower.Cache) -> G.Graph:
  match omit:
    case True{}: G.Outside{}
    case False{}: G.grow(book, n, bit, k, s, cache)

def block(omit: Bool, n: Nat, bit: A.Key, k: A.Key, s: D.Layout, cache: Lower.Cache) -> G.Graph:
  build(Targets.Empty{}, omit, n, bit, k, s, cache)

def built(+size: Nat, +omit: Bool, +n: Nat, +bit: A.Key, +k: A.Key, +s: D.Layout, +cache: Lower.Cache) ->
    {build(Targets.table(size), omit, n, bit, k, s, cache) == block(omit, n, bit, k, s, cache) : G.Graph}:
  match omit:
    case True{}: {==}
    case False{}: G.grown(size, n, bit, k, s, cache)

def rows(+book: Targets.Table, low: Nat, +n: Nat, +bit: A.Key, +k: A.Key, +s: D.Layout, +cache: Lower.Cache) -> G.Graph:
  match low n:
    case 0n _: build(book, skip(n, k), n, bit, k, s, cache)
    case 1n+_ 0n: G.graph(0n, bit, k, s, cache)
    case 1n++i 1n++d:
      +next = A.double(bit)
      l r = rows(book, i, d, next, k, s, cache) rows(book, i, d, next, A.combine(k, bit), s, cache)
      G.partition(l, r)

def grid(low: Nat, n: Nat, bit: A.Key, k: A.Key, s: D.Layout, cache: Lower.Cache) -> G.Graph:
  rows(Targets.Empty{}, low, n, bit, k, s, cache)

def prepared(+size: Nat, +low: Nat, +n: Nat, +bit: A.Key, +k: A.Key, +s: D.Layout, +cache: Lower.Cache) ->
    {rows(Targets.table(size), low, n, bit, k, s, cache) == grid(low, n, bit, k, s, cache) : G.Graph}:
  match low n:
    case 0n _: built(size, skip(n, k), n, bit, k, s, cache)
    case 1n+_ 0n: {==}
    case 1n++i 1n++d:
      +book = Targets.table(size)
      +next = A.double(bit)
      +j = A.combine(k, bit)
      G.partition_equal(rows(book, i, d, next, k, s, cache), rows(book, i, d, next, j, s, cache),
        grid(i, d, next, k, s, cache), grid(i, d, next, j, s, cache),
        prepared(size, i, d, next, k, s, cache), prepared(size, i, d, next, j, s, cache))

def graph(+w: Nat, p: M.Pairing, owner: Bool, cache: Lower.Cache) -> G.Graph:
  rows(Targets.table(Nat.min(w, 6n)), 13n, w, A.one(), A.zero(), D.Layout{p, owner, w}, cache)

def leaf(on: Bool, k: U32, a: Array<U32>) -> Array<U32> & Q.Ranks:
  match on:
    case False{}: (a, Q.Rank{P.Drawn{}})
    case True{}:
      Ranks.rank(a[k])

def walk(n: Nat, +bit: U32, +k: U32, +s: D.Layout, +sort: Bool, state: Ranks.State) -> Array<U32> & Q.Ranks:
  match n:
    case 0n:
      (a, prev) = state
      Ranks.joined(prev, leaf(D.candidates(s, A.small(k)), index(representative(D.frame(s, A.small(k)), sort)), a))
    case 1n++d:
      (a, prev) = state
      +next = U32.shl(bit)
      l = walk(d, next, k, s, sort, Ranks.start(a))
      Ranks.joined(prev, walk(d, next, U32.or(k, bit), s, sort, Ranks.left(l)))

def freeze(n: Nat, bit: U32, k: U32, s: D.Layout, sort: Bool, a: Array<U32>) -> Array<U32> & Q.Ranks:
  walk(n, bit, k, s, sort, Ranks.start(a))

# Once propagation ends the label array is read-only. Give each of
# eight subtrees its own copy so their lookups can run independently.
def blocks(branches: Nat, n: Nat, +bit: U32, +k: U32, +s: D.Layout, +sort: Bool, copies: Array<U32> & Array<U32>) -> Q.Ranks:
  match branches n:
    case _ 0n:
      (a, _) = copies
      Ranks.finish(freeze(0n, bit, k, s, sort, a))
    case 0n 1n++d:
      (a, b) = copies
      +next = U32.shl(bit)
      l r = freeze(d, next, k, s, sort, a) freeze(d, next, U32.or(k, bit), s, sort, b)
      Q.join(Ranks.finish(l), Ranks.finish(r))
    case 1n++j 1n++d:
      (a, b) = copies
      +next = U32.shl(bit)
      l r = blocks(j, d, next, k, s, sort, Array.clone(U32, a)) blocks(j, d, next, U32.or(k, bit), s, sort, Array.clone(U32, b))
      Q.join(l, r)

def expand(w: Nat, s: D.Layout, sort: Bool, a: Array<U32>) -> Q.Ranks:
  Q.prefix(18n, blocks(2n, w, 1, 0, s, sort, Array.clone(U32, a)))

def halves(g: G.Graph, compact: Bool, sort: Bool, p: M.Pairing) -> Mask.Work & Mask.Work:
  match p:
    case M.Together{_, _}: Links.halves(~index, ~link, g, compact, sort, 22n, Mask.Kings{}, Mask.Both{})
    case M.Apart{_, _}: Links.halves(~index, ~link, g, compact, sort, 22n, Mask.Second{}, Mask.First{})

def solve(+w: Nat, +p: M.Pairing, g: G.Graph) -> Array<U32>:
  +sort = I.ordered_pair(p)
  Mask.paired(~index, 1024n, sort, halves(g, Nat.is_eq(w, 25n), sort, p))

# Matching the width keeps the queue unevaluated during symbolic proofs.
def labels(w: Nat, p: M.Pairing, g: G.Graph) -> Array<U32>:
  match w:
    case 0n: Array.new(U32, 0n, 0)
    case 1n+n: solve(1n+n, p, g)

def proposal(+w: Nat, +p: M.Pairing, owner: Bool, g: G.Graph) -> Q.Ranks:
  expand(w, D.Layout{p, owner, w}, I.ordered_pair(p), labels(w, p, g))
