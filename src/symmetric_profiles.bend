import Base
import ../laws/laws.bend as L
import ./officer_geometry.bend as Geo
import ./officer_atlas.bend as Atlas
import ./board_symmetry.bend as S
import ./square_range.bend as Range
import ./four_man_symmetry.bend as Match
import ./four_man_graph.bend as D
import ./four_man_index.bend as I
import ./four_man_material.bend as M
import ./wave_map.bend as Map
import ./four_man_layers.bend as G
import ./four_man_sparse_edges.bend as Edges
import ./four_man_convergence.bend as F
import ./capture_tables.bend as Lower
import ./profile_table.bend as Profile
import ./graph_profiles.bend as Q
import ./clock_profile.bend as P
import ./wdl_trie.bend as T
import ./table_address.bend as A
import ./king_safety.bend as K
import ./three_man_index.bend as Index
import ./kvk_move.bend as Move

# The move equations are checked directly in one octant. Each other
# address must match a directly checked representative at every clock.
# The second army can also reuse the first army at the same address.
type Plan is Data:
  Original{}
  Reflected{first: D.Layout}

def direct(+s: D.Layout, +k: A.Key) -> Bool:
  +raw = D.frame(s, k)
  Atlas.triangle(raw) || U32.is_ne(U32.shrn(raw, 25n), 0) || Bool.not(D.candidates(s, k))

# Work in the stored orientation, even for a color-reflected table.
# Conjugating a transposition by the rank flip exchanges the two axes.
def target(+s: D.Layout, k: A.Key) -> U32:
  match s:
    case D.Layout{p, _, w}:
      I.packed(w, Map.representative(D.frame(s, k), I.ordered_pair(p)))

def transform(+s: D.Layout, k: A.Key) -> U32:
  match s:
    case D.Layout{_, +owner, +w}:
      Atlas.transform(owner, w, D.frame(s, k))

def eligible(+s: D.Layout, +k: A.Key, +j: U32) -> Bool:
  +a = D.slot_address(s, A.small(j))
  direct(s, a) && Match.eligible(transform(s, k), False{}, s, s, k, a)

def aligned(+s: D.Layout, +k: A.Key, +j: U32, yes: {eligible(s, k, j) == True{} : Bool}) ->
    {direct(s, D.address(s, A.small(j))) && Match.eligible(transform(s, k), False{}, s, s, k, D.address(s, A.small(j))) == True{} : Bool}:
  %D.addressed(s, A.small(j)) : {direct(s, _) && Match.eligible(transform(s, k), False{}, s, s, k, _) == True{} : Bool}
  yes

def vertex(t: Q.Ranks, +s: D.Layout, cache: Lower.Cache, +k: A.Key) -> G.Graph:
  G.vertex(Q.immediate(t), s, cache, k, Edges.enabled(s, k))

def same(t: Q.Ranks, +all: Q.Ranks, +j: U32) -> Bool:
  match t:
    case Q.Rank{p}: Profile.equal(p, Q.lookup(all, j))
    case Q.Branch{_, _}: False{}
    case Q.Quad{_, _, _, _}: False{}

# An alias needs a directly checked target. If this fails, the solver
# rejects the proposal and uses its general generation path.
def alias(+s: D.Layout, +k: A.Key, all: Q.Ranks, t: Q.Ranks) -> Bool:
  +j = target(s, k)
  eligible(s, k, j) && same(t, all, j)

def direct_check(+t: Q.Ranks, all: Q.Ranks, s: D.Layout, cache: Lower.Cache, k: A.Key) -> Bool:
  Q.check(all, vertex(t, s, cache, k), t)

# If both armies have the same officer, exchanging colors and
# returning to the triangle lets us check just one turn. Require
# the destination to be a directly checked node with no further swap.
def exchange(+s: D.Layout, +k: A.Key) -> Bool:
  match s:
    case D.Layout{p, _, _}:
      +v = D.raw(s, k)
      D.candidates(s, k) && (I.equal_split(p) && U32.is_zero(U32.and(v, 503316481)))

def excluded(+s: D.Layout, +k: A.Key, no: {D.candidates(s, k) == False{} : Bool}) ->
    {exchange(s, k) == False{} : Bool}:
  match s:
    case D.Layout{+p, _, _}:
      %Equal.sym(Bool, D.candidates(s, k), False{}, no) :
        {_ && (I.equal_split(p) && U32.is_zero(U32.and(D.raw(s,k), 503316481))) == False{} : Bool}
      {==}

def switched(+v: U32) -> U32:
  U32.or(1, U32.or(U32.shln(U32.and(v, 516222), 6n), U32.shrn(U32.and(v, 33038208), 6n)))

def opposite(+s: D.Layout, k: A.Key) -> U32:
  match s:
    case D.Layout{_, _, w}: I.packed(w, Map.representative(switched(D.raw(s, k)), False{}))

def rotation(s: D.Layout, k: A.Key) -> U32: Atlas.code(switched(D.raw(s, k)))

def matches(+s: D.Layout, +k: A.Key, +a: A.Key) -> Bool:
  (direct(s, a) && Bool.not(exchange(s, a))) && Match.eligible(rotation(s, k), True{}, s, s, k, a)

def distinct(+s: D.Layout, k: A.Key, j: U32) -> Bool:
  matches(s, k, D.slot_address(s, A.small(j)))

def swapped(+s: D.Layout, +k: A.Key, all: Q.Ranks, t: Q.Ranks) -> Bool:
  +j = opposite(s, k)
  distinct(s, k, j) && same(t, all, j)

def resolve(use: Bool, t: Q.Ranks, all: Q.Ranks, s: D.Layout, cache: Lower.Cache, k: A.Key) -> Bool:
  match use:
    case True{}: swapped(s, k, all, t)
    case False{}: direct_check(t, all, s, cache, k)

def support(+t: Q.Ranks, all: Q.Ranks, +s: D.Layout, cache: Lower.Cache, +k: A.Key) -> Bool:
  match t:
    case Q.Rank{_}: resolve(exchange(s, k), t, all, s, cache, k)
    case _: False{}

def original(local: Bool, +s: D.Layout, cache: Lower.Cache, +k: A.Key, all: Q.Ranks, t: Q.Ranks) -> Bool:
  match local:
    case True{}: support(t, all, s, cache, k)
    case False{}: alias(s, k, all, t)

def mirror(on: Bool, s: D.Layout, cache: Lower.Cache, k: A.Key, all: Q.Ranks, t: Q.Ranks) -> Bool:
  match on:
    case True{}: True{}
    case False{}: direct_check(t, all, s, cache, k)

def check(plan: Plan, +s: D.Layout, cache: Lower.Cache, +k: A.Key, all: Q.Ranks, t: Q.Ranks) -> Bool:
  match plan:
    case Original{}: original(direct(s, k), s, cache, k, all, t)
    case Reflected{first}: mirror(Match.eligible(2, True{}, s, first, k, k), s, cache, k, all, t)

def verify(+plan: Plan, n: Nat, +stride: A.Key, +prefix: A.Key, +s: D.Layout, +cache: Lower.Cache, +all: Q.Ranks, +t: Q.Ranks) -> Bool:
  match n:
    case 0n: check(plan, s, cache, prefix, all, t)
    case 1n++d:
      +next = A.double(stride)
      l r = verify(plan, d, next, prefix, s, cache, all, Q.child(False{}, t)) verify(plan, d, next, A.combine(prefix, stride), s, cache, all, Q.child(True{}, t))
      l && r

def root(plan: Plan, w: Nat, s: D.Layout, cache: Lower.Cache, +t: Q.Ranks) -> Bool:
  verify(plan, w, A.one(), A.zero(), s, cache, t, t)

# Only full-width tables are eligible for the geometric certificate.
# Keep the board size symbolic during proof checking so Bend runs the
# finite geometry checks just once in the generated program.
def squares(+width: Nat) -> Nat: Bool.pick(Nat, I.full_width(width), 64n, 0n)

def accepts(+depth: Nat, +w: Nat, +p: M.Pairing, +owner: Bool, cache: Lower.Cache, t: Q.Ranks) -> Bool:
  root(Original{}, w, D.Layout{p, owner, w}, cache, t) && (Nat.is_eq(depth, 64n) && S.checked(depth))

def unused(+t: Q.Ranks, +s: D.Layout, +cache: Lower.Cache, +k: A.Key, no: {D.candidates(s, k) == False{} : Bool}) ->
    {vertex(t, s, cache, k) == G.Outside{} : G.Graph}:
  %Equal.sym(Bool, Edges.enabled(s, k), Edges.usable(D.candidates(s, k), u => Edges.position(s, k)), Edges.active(s, k)) :
    {G.vertex(Q.immediate(t), s, cache, k, _) == G.Outside{} : G.Graph}
  %Equal.sym(Bool, D.candidates(s, k), False{}, no) :
    {G.vertex(Q.immediate(t), s, cache, k, Edges.usable(_, u => Edges.position(s, k))) == G.Outside{} : G.Graph}
  {==}

# For a whole omitted region, check the numeric location instead of
# fetching each reflected clock profile from the expanded trie.
def sort(s: D.Layout) -> Bool:
  match s:
    case D.Layout{p, _, _}: I.ordered_pair(p)

def label(+s: D.Layout, k: A.Key) -> U32: Map.representative(D.frame(s,k), sort(s))

def coincident(+s: D.Layout, +k: A.Key, +j: U32) -> Bool:
  +a = D.slot_address(s, A.small(j))
  eligible(s, k, j) && U32.is_eq(label(s, k), label(s, a))

def fast(here: Bool, +s: D.Layout, +k: A.Key) -> Bool:
  match here:
    case True{}: Bool.not(D.candidates(s, k))
    case False{}: coincident(s, k, target(s, k))

def ready(n: Nat, +bit: A.Key, +k: A.Key, +s: D.Layout) -> Bool:
  match n:
    case 0n: fast(direct(s, k), s, k)
    case 1n++d:
      +next = A.double(bit)
      a b = ready(d, next, k, s) ready(d, next, A.combine(k, bit), s)
      a && b

def reflexive(+n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n++d: reflexive(d)

def equal_self(+p: P.Profile) -> {Profile.equal(p, p) == True{} : Bool}:
  match p:
    case P.WinIn{+n}: reflexive(n)
    case P.LossIn{+n}: reflexive(n)
    case P.Drawn{}: {==}

# A common certificate can justify the omitted parts of a white-first
# graph. It never omits an equation for a direct chess position.
def in_triangle(+s: D.Layout, +a: A.Key, yes: {Atlas.triangle(D.frame(s, a)) == True{} : Bool}) ->
    {direct(s, a) == True{} : Bool}:
  %Equal.sym(Bool, Atlas.triangle(D.frame(s, a)), True{}, yes) :
    {_ || U32.is_ne(U32.shrn(D.frame(s, a), 25n), 0) || Bool.not(D.candidates(s, a)) == True{} : Bool}
  {==}

def common_target(+p: M.Pairing, +w: Nat, +k: A.Key, +j: U32,
    +yes: {Atlas.reuse(I.ordered_pair(p), w, D.frame(Geo.home(p, w), k),
        D.frame(Geo.home(p, w), D.slot_address(Geo.home(p, w), A.small(j)))) == True{} : Bool}) ->
    {coincident(Geo.home(p, w), k, j) == True{} : Bool}:
  +s = Geo.home(p, w)
  +a = D.slot_address(s, A.small(j))
  +v = D.frame(s, k)
  +z = D.frame(s, a)
  +f = transform(s, k)
  +tri = Atlas.triangle(z)
  +fits = Geo.regular(I.ordered_pair(p), f, False{}, v, z)
  +eq = U32.is_eq(label(s, k), label(s, a))
  +both = K.and_left(tri && fits, eq, yes)
  Range.holds(eligible(s, k, j), eq,
    Range.holds(direct(s, a), Match.eligible(f, False{}, s, s, k, a),
      in_triangle(s, a, K.and_left(tri, fits, both)),
      Geo.eligible(f, False{}, p, w, k, a, K.and_right(tri, fits, both))), K.and_right(tri && fits, eq, yes))

def common_case(+here: Bool, +p: M.Pairing, +w: Nat, +k: A.Key,
    eq: {Geo.occupancy(I.ordered_pair(p), Atlas.frame(w, k)) == D.candidates(Geo.home(p, w), k) : Bool},
    yes: {Atlas.inspect(here, I.ordered_pair(p), w, Atlas.frame(w, k)) == True{} : Bool}) ->
    {fast(here, Geo.home(p, w), k) == True{} : Bool}:
  match here:
    case True{}:
      %eq : {Bool.not(_) == True{} : Bool}
      yes
    case False{}: common_target(p, w, k, target(Geo.home(p, w), k), yes)

def common_leaf(+p: M.Pairing, +w: Nat, +k: A.Key,
    +yes: {Atlas.test(False{}, I.ordered_pair(p), w, Atlas.frame(w, k)) == True{} : Bool}) ->
    {fast(direct(Geo.home(p, w), k), Geo.home(p, w), k) == True{} : Bool}:
  +raw = Atlas.frame(w, k)
  +s = Geo.home(p, w)
  +sorted = I.ordered_pair(p)
  +fst = U32.is_eq(Match.rights(raw), 0)
  +here = Atlas.primary(sorted, raw)
  +snd = Atlas.inspect(here, sorted, w, raw)
  +eq = Geo.unrestricted(p, True{}, raw, K.and_left(fst, snd, yes))
  %eq : {fast(Atlas.triangle(raw) || U32.is_ne(U32.shrn(raw, 25n), 0) || Bool.not(_), s, k) == True{} : Bool}
  common_case(here, p, w, k, eq, K.and_right(fst, snd, yes))

def common(+n: Nat, +bit: A.Key, +k: A.Key, +p: M.Pairing, +w: Nat,
    +yes: {Atlas.block(False{}, I.ordered_pair(p), w, n, bit, k) == True{} : Bool}) ->
    {ready(n, bit, k, Geo.home(p, w)) == True{} : Bool}:
  match n:
    case 0n: common_leaf(p, w, k, Atlas.leaf(False{},I.ordered_pair(p),w,bit,k,yes))
    case 1n++d:
      +next = A.double(bit)
      +j = A.combine(k, bit)
      +s = Geo.home(p, w)
      +a = Atlas.block(False{}, I.ordered_pair(p), w, d, next, k)
      +b = Atlas.block(False{}, I.ordered_pair(p), w, d, next, j)
      +both = Atlas.split(False{},I.ordered_pair(p),w,d,bit,k,yes)
      Range.holds(ready(d, next, k, s), ready(d, next, j, s),
        common(d, next, k, p, w, K.and_left(a, b, both)), common(d, next, j, p, w, K.and_right(a, b, both)))

def reflected(+w: Nat, +p: M.Pairing, cache: Lower.Cache, t: Q.Ranks) -> Bool:
  root(Reflected{D.Layout{p, True{}, w}}, w, D.Layout{p, False{}, w}, cache, t)

# Following a key reaches its geometric representative. For equal
# armies, the separate color exchange can then resolve one more step.
def at_leaf(+all: Q.Ranks, +s: D.Layout, +c: Lower.Cache, +k: A.Key, +t: Q.Ranks, +j: U32,
            +ok: {support(t, all, s, c, k) == True{} : Bool}) ->
    {support(Q.Rank{Q.lookup(t, j)}, all, s, c, k) == True{} : Bool}:
  match t:
    case Q.Rank{_}: ok
    case Q.Branch{_, _}: Empty.absurd({support(Q.Rank{Q.lookup(t, j)}, all, s, c, k) == True{} : Bool}, Move.absurd_bool(ok))
    case Q.Quad{_, _, _, _}: Empty.absurd({support(Q.Rank{Q.lookup(t, j)}, all, s, c, k) == True{} : Bool}, Move.absurd_bool(ok))

def branch(+high: Bool, +n: Nat, +stride: A.Key, +prefix: A.Key, +s: D.Layout, +cache: Lower.Cache, +all: Q.Ranks, +t: Q.Ranks,
           ok: {verify(Original{}, 1n+n, stride, prefix, s, cache, all, t) == True{} : Bool}) ->
    {verify(Original{}, n, A.double(stride), T.next_prefix(high, stride, prefix), s, cache, all, Q.child(high, t)) == True{} : Bool}:
  match high:
    case False{}: K.and_left(verify(Original{}, n, A.double(stride), prefix, s, cache, all, Q.child(False{}, t)),
      verify(Original{}, n, A.double(stride), A.combine(prefix, stride), s, cache, all, Q.child(True{}, t)), ok)
    case True{}: K.and_right(verify(Original{}, n, A.double(stride), prefix, s, cache, all, Q.child(False{}, t)),
      verify(Original{}, n, A.double(stride), A.combine(prefix, stride), s, cache, all, Q.child(True{}, t)), ok)

def local_check(+s: D.Layout, +cache: Lower.Cache, +k: A.Key, +all: Q.Ranks, +t: Q.Ranks,
                ok: {check(Original{}, s, cache, k, all, t) == True{} : Bool},
                here: {direct(s, k) == True{} : Bool}) -> {support(t, all, s, cache, k) == True{} : Bool}:
  %here : {original(_, s, cache, k, all, t) == True{} : Bool}
  ok

def follow(+n: Nat, +stride: A.Key, +prefix: A.Key, +s: D.Layout, +cache: Lower.Cache, +all: Q.Ranks, +t: Q.Ranks, +j: U32,
           ok: {verify(Original{}, n, stride, prefix, s, cache, all, t) == True{} : Bool},
           here: {direct(s, T.address(n, stride, prefix, A.small(j))) == True{} : Bool}) ->
    {support(Q.Rank{Q.lookup(t, j)}, all, s, cache, T.address(n, stride, prefix, A.small(j))) == True{} : Bool}:
  match n:
    case 0n: at_leaf(all, s, cache, prefix, t, j, local_check(s, cache, prefix, all, t, ok, here))
    case 1n++d:
      +high = Q.bit(j)
      +next = A.double(stride)
      +base = T.next_prefix(high, stride, prefix)
      +sub = Q.child(high, t)
      +key = U32.shr(j)
      +a = T.address(d, next, base, A.small(key))
      %Equal.sym(P.Profile, Q.lookup(t, j), Q.lookup(sub, key), Q.next_lookup(j, high, t)) :
        {support(Q.Rank{_}, all, s, cache, a) == True{} : Bool}
      follow(d, next, base, s, cache, all, sub, key, branch(high, d, stride, prefix, s, cache, all, t, ok), here)

def width(s: D.Layout) -> Nat:
  match s:
    case D.Layout{_, _, w}: w

def found(+s: D.Layout, +cache: Lower.Cache, +all: Q.Ranks, +j: U32,
          ok: {root(Original{}, width(s), s, cache, all) == True{} : Bool},
          here: {direct(s, D.address(s, A.small(j))) == True{} : Bool}) ->
    {support(Q.Rank{Q.lookup(all, j)}, all, s, cache, D.address(s, A.small(j))) == True{} : Bool}:
  match s:
    case D.Layout{_, _, +w}: follow(w, A.one(), A.zero(), s, cache, all, all, j, ok, here)

def identical(+t: Q.Ranks, +all: Q.Ranks, +j: U32, yes: {same(t, all, j) == True{} : Bool}) ->
    {t == Q.Rank{Q.lookup(all, j)} : Q.Ranks}:
  match t:
    case Q.Rank{+p}: Equal.cong(P.Profile, Q.Ranks, v => Q.Rank{v}, p, Q.lookup(all, j), Profile.equal_sound(p, Q.lookup(all, j), yes))
    case Q.Branch{_, _}: Empty.absurd({t == Q.Rank{Q.lookup(all, j)} : Q.Ranks}, Move.absurd_bool(yes))
    case Q.Quad{_, _, _, _}: Empty.absurd({t == Q.Rank{Q.lookup(all, j)} : Q.Ranks}, Move.absurd_bool(yes))

def checked(+n: Nat, +h: Nat, +s: D.Layout, +cache: Lower.Cache, +k: A.Key, +all: Q.Ranks, +t: Q.Ranks,
            below: {Nat.is_lt(h, 100n) == True{} : Bool},
            ok: {direct_check(t, all, s, cache, k) == True{} : Bool},
            good: D.Valid(s, n, 1n+h, Q.project(n, all)), base: Lower.Good(cache)) ->
    {Q.project(1n+n, t) == T.Uniform{D.slot(s, 1n+n, h, k)} : T.Table}:
  +v = vertex(t, s, cache, k)
  %Q.checked_node(n, h, all, v, t, below, ok) : {_ == T.Uniform{D.slot(s, 1n+n, h, k)} : T.Table}
  G.vertex_correct(Q.immediate(t), Edges.enabled(s, k), s, cache, k, 1n+n, h, Q.project(n, all),
    Equal.sym(Bool, Edges.enabled(s, k), D.enabled(s, k), Edges.enabled_exact(s, k)), good, base)

def exchanged(+depth: Nat, +n: Nat, +h: Nat, +s: D.Layout, +cache: Lower.Cache, +k: A.Key, +all: Q.Ranks, +t: Q.Ranks, +j: U32,
           eq: {depth == 64n : Nat}, cert: {S.checked(depth) == True{} : Bool},
           below: {Nat.is_lt(h, 100n) == True{} : Bool}, whole: {root(Original{}, width(s), s, cache, all) == True{} : Bool},
           +enabled: {distinct(s, k, j) == True{} : Bool}, yes: {same(t, all, j) == True{} : Bool},
           good: D.Valid(s, n, 1n+h, Q.project(n, all)), base: Lower.Good(cache)) ->
    {Q.project(1n+n, t) == T.Uniform{D.slot(s, 1n+n, h, k)} : T.Table}:
  +a = D.address(s, A.small(j))
  +f = rotation(s, k)
  +can = Match.eligible(f, True{}, s, s, k, a)
  +local = direct(s, a)
  +stop = Bool.not(exchange(s, a))
  +ok = Equal.trans(Bool, matches(s, k, a), distinct(s, k, j), True{},
    Equal.sym(Bool, distinct(s, k, j), matches(s, k, a), Equal.cong(A.Key, Bool, u => matches(s, k, u), D.slot_address(s, A.small(j)), a, D.addressed(s, A.small(j)))), enabled)
  +pair = K.and_left(local && stop, can, ok)
  +at = found(s, cache, all, j, whole, K.and_left(local, stop, pair))
  +equal = Match.equal(depth, f, True{}, s, s, k, a, 1n+n, h, eq, cert, K.and_right(local && stop, can, ok))
  +other = {Q.Rank{Q.lookup(all, j)} : Q.Ranks}
  %Equal.sym(Q.Ranks, t, other, identical(t, all, j, yes)) :
    {Q.project(1n+n, _) == T.Uniform{D.slot(s, 1n+n, h, k)} : T.Table}
  %Equal.sym(L.WDL, D.slot(s, 1n+n, h, k), D.slot(s, 1n+n, h, a), equal) :
    {Q.project(1n+n, other) == T.Uniform{_} : T.Table}
  checked(n, h, s, cache, a, all, other, below,
    Equal.trans(Bool, direct_check(other, all, s, cache, a), support(other, all, s, cache, a), True{},
      Equal.sym(Bool, support(other, all, s, cache, a), direct_check(other, all, s, cache, a),
        Equal.cong(Bool, Bool, b => resolve(b, other, all, s, cache, a), exchange(s, a), False{}, K.not_true(exchange(s, a), K.and_right(local, stop, pair)))), at),
    good, base)

def resolved(+use: Bool, +depth: Nat, +n: Nat, +h: Nat, +s: D.Layout, +cache: Lower.Cache, +k: A.Key, +all: Q.Ranks, +t: Q.Ranks,
                eq: {depth == 64n : Nat}, cert: {S.checked(depth) == True{} : Bool},
                below: {Nat.is_lt(h, 100n) == True{} : Bool}, whole: {root(Original{}, width(s), s, cache, all) == True{} : Bool},
                +yes: {resolve(use, t, all, s, cache, k) == True{} : Bool},
                good: D.Valid(s, n, 1n+h, Q.project(n, all)), base: Lower.Good(cache)) ->
    {Q.project(1n+n, t) == T.Uniform{D.slot(s, 1n+n, h, k)} : T.Table}:
  match use:
    case False{}: checked(n, h, s, cache, k, all, t, below, yes, good, base)
    case True{}:
      +j = opposite(s, k)
      +a = distinct(s, k, j)
      +b = same(t, all, j)
      exchanged(depth, n, h, s, cache, k, all, t, j, eq, cert, below, whole, K.and_left(a, b, yes), K.and_right(a, b, yes), good, base)

def supported(+depth: Nat, +n: Nat, +h: Nat, +s: D.Layout, +cache: Lower.Cache, +k: A.Key, +all: Q.Ranks, +t: Q.Ranks,
                eq: {depth == 64n : Nat}, cert: {S.checked(depth) == True{} : Bool},
                below: {Nat.is_lt(h, 100n) == True{} : Bool}, whole: {root(Original{}, width(s), s, cache, all) == True{} : Bool},
                +yes: {support(t, all, s, cache, k) == True{} : Bool},
                good: D.Valid(s, n, 1n+h, Q.project(n, all)), base: Lower.Good(cache)) ->
    {Q.project(1n+n, t) == T.Uniform{D.slot(s, 1n+n, h, k)} : T.Table}:
  match t:
    case Q.Rank{_}: resolved(exchange(s, k), depth, n, h, s, cache, k, all, t, eq, cert, below, whole, yes, good, base)
    case Q.Branch{_, _}: Empty.absurd({Q.project(1n+n, t) == T.Uniform{D.slot(s, 1n+n, h, k)} : T.Table}, Move.absurd_bool(yes))
    case Q.Quad{_, _, _, _}: Empty.absurd({Q.project(1n+n, t) == T.Uniform{D.slot(s, 1n+n, h, k)} : T.Table}, Move.absurd_bool(yes))

def reused(+depth: Nat, +n: Nat, +h: Nat, +s: D.Layout, +cache: Lower.Cache, +k: A.Key, +all: Q.Ranks, +t: Q.Ranks, +j: U32,
           +eq: {depth == 64n : Nat}, +cert: {S.checked(depth) == True{} : Bool},
           below: {Nat.is_lt(h, 100n) == True{} : Bool}, +whole: {root(Original{}, width(s), s, cache, all) == True{} : Bool},
           +enabled: {eligible(s, k, j) == True{} : Bool}, yes: {same(t, all, j) == True{} : Bool},
           good: D.Valid(s, n, 1n+h, Q.project(n, all)), base: Lower.Good(cache)) ->
    {Q.project(1n+n, t) == T.Uniform{D.slot(s, 1n+n, h, k)} : T.Table}:
  +a = D.address(s, A.small(j))
  +f = transform(s, k)
  +can = Match.eligible(f, False{}, s, s, k, a)
  +local = direct(s, a)
  +ok = aligned(s, k, j, enabled)
  +at = found(s, cache, all, j, whole, K.and_left(local, can, ok))
  +equal = Match.equal(depth, f, False{}, s, s, k, a, 1n+n, h, eq, cert, K.and_right(local, can, ok))
  +other = {Q.Rank{Q.lookup(all, j)} : Q.Ranks}
  %Equal.sym(Q.Ranks, t, other, identical(t, all, j, yes)) :
    {Q.project(1n+n, _) == T.Uniform{D.slot(s, 1n+n, h, k)} : T.Table}
  %Equal.sym(L.WDL, D.slot(s, 1n+n, h, k), D.slot(s, 1n+n, h, a), equal) :
    {Q.project(1n+n, other) == T.Uniform{_} : T.Table}
  supported(depth, n, h, s, cache, a, all, other, eq, cert, below, whole, at, good, base)

def original_ok(+local: Bool, +depth: Nat, +n: Nat, +h: Nat, +s: D.Layout, +cache: Lower.Cache, +k: A.Key, +all: Q.Ranks, +t: Q.Ranks,
                +eq: {depth == 64n : Nat}, +cert: {S.checked(depth) == True{} : Bool},
                below: {Nat.is_lt(h, 100n) == True{} : Bool}, +whole: {root(Original{}, width(s), s, cache, all) == True{} : Bool},
                +yes: {original(local, s, cache, k, all, t) == True{} : Bool},
                good: D.Valid(s, n, 1n+h, Q.project(n, all)), base: Lower.Good(cache)) ->
    {Q.project(1n+n, t) == T.Uniform{D.slot(s, 1n+n, h, k)} : T.Table}:
  match local:
    case True{}: supported(depth, n, h, s, cache, k, all, t, eq, cert, below, whole, yes, good, base)
    case False{}:
      +j = target(s, k)
      +a = eligible(s, k, j)
      +b = same(t, all, j)
      reused(depth, n, h, s, cache, k, all, t, j, eq, cert, below, whole, K.and_left(a, b, yes), K.and_right(a, b, yes), good, base)

def mirror_ok(+on: Bool, +depth: Nat, +n: Nat, +h: Nat, +s: D.Layout, +first: D.Layout, +cache: Lower.Cache, +k: A.Key, +all: Q.Ranks, +t: Q.Ranks,
              eq: {depth == 64n : Nat}, cert: {S.checked(depth) == True{} : Bool},
              below: {Nat.is_lt(h, 100n) == True{} : Bool}, valid: {Q.project(1n+n, t) == T.Uniform{D.slot(first, 1n+n, h, k)} : T.Table},
              enabled: {Match.eligible(2, True{}, s, first, k, k) == on : Bool},
              yes: {mirror(on, s, cache, k, all, t) == True{} : Bool},
              good: D.Valid(s, n, 1n+h, Q.project(n, all)), base: Lower.Good(cache)) ->
    {Q.project(1n+n, t) == T.Uniform{D.slot(s, 1n+n, h, k)} : T.Table}:
  match on:
    case False{}: checked(n, h, s, cache, k, all, t, below, yes, good, base)
    case True{}:
      +same = Match.equal(depth, 2, True{}, s, first, k, k, 1n+n, h, eq, cert, enabled)
      %Equal.sym(L.WDL, D.slot(s, 1n+n, h, k), D.slot(first, 1n+n, h, k), same) :
        {Q.project(1n+n, t) == T.Uniform{_} : T.Table}
      valid

# For the reflected army, the corresponding subtree of the first army
# has already been proved correct at this depth.
def Basis(plan: Plan, +n: Nat, +stride: A.Key, +prefix: A.Key, +s: D.Layout, +cache: Lower.Cache, +all: Q.Ranks, +t: Q.Ranks, +f: Nat, +h: Nat) -> Data:
  match plan:
    case Original{}: {root(Original{}, width(s), s, cache, all) == True{} : Bool}
    case Reflected{+first}: T.Good(D.slot(first, f, h), n, stride, prefix, Q.project(f, t))

def leaf(+plan: Plan, +depth: Nat, +n: Nat, +h: Nat, +s: D.Layout, +cache: Lower.Cache, +bit: A.Key, +k: A.Key, +all: Q.Ranks, +t: Q.Ranks,
         eq: {depth == 64n : Nat}, cert: {S.checked(depth) == True{} : Bool},
         below: {Nat.is_lt(h, 100n) == True{} : Bool}, valid: Basis(plan, 0n, bit, k, s, cache, all, t, 1n+n, h),
         yes: {check(plan, s, cache, k, all, t) == True{} : Bool},
         good: D.Valid(s, n, 1n+h, Q.project(n, all)), base: Lower.Good(cache)) ->
    {Q.project(1n+n, t) == T.Uniform{D.slot(s, 1n+n, h, k)} : T.Table}:
  match plan:
    case Original{}: original_ok(direct(s, k), depth, n, h, s, cache, k, all, t, eq, cert, below, valid, yes, good, base)
    case Reflected{+first}: mirror_ok(Match.eligible(2, True{}, s, first, k, k), depth, n, h, s, first, cache, k, all, t, eq, cert, below, valid, {==}, yes, good, base)

def child_basis(+plan: Plan, +n: Nat, +stride: A.Key, +prefix: A.Key, +s: D.Layout, +cache: Lower.Cache, +all: Q.Ranks, +t: Q.Ranks,
                +f: Nat, +h: Nat, +high: Bool, valid: Basis(plan, 1n+n, stride, prefix, s, cache, all, t, f, h)) ->
    Basis(plan, n, A.double(stride), T.next_prefix(high, stride, prefix), s, cache, all, Q.child(high, t), f, h):
  match plan high:
    case Original{} _: valid
    case Reflected{+first} False{}:
      (left, _) = valid
      %Q.projected_child(f, False{}, t) : T.Good(D.slot(first, f, h), n, A.double(stride), prefix, _)
      left
    case Reflected{+first} True{}:
      (_, right) = valid
      %Q.projected_child(f, True{}, t) : T.Good(D.slot(first, f, h), n, A.double(stride), A.combine(prefix, stride), _)
      right

def step(+plan: Plan, +depth: Nat, +n: Nat, +stride: A.Key, +prefix: A.Key, +s: D.Layout, +cache: Lower.Cache,
         +all: Q.Ranks, +t: Q.Ranks, +f: Nat, +h: Nat, +eq: {depth == 64n : Nat}, +cert: {S.checked(depth) == True{} : Bool},
         +below: {Nat.is_lt(h, 100n) == True{} : Bool}, +valid: Basis(plan, n, stride, prefix, s, cache, all, t, 1n+f, h),
         +yes: {verify(plan, n, stride, prefix, s, cache, all, t) == True{} : Bool},
         +good: D.Valid(s, f, 1n+h, Q.project(f, all)), +base: Lower.Good(cache)) ->
    T.Good(D.slot(s, 1n+f, h), n, stride, prefix, Q.project(1n+f, t)):
  match n:
    case 0n: leaf(plan, depth, f, h, s, cache, stride, prefix, all, t, eq, cert, below, valid, yes, good, base)
    case 1n++d:
      +next = A.double(stride)
      +right = A.combine(prefix, stride)
      +l = Q.child(False{}, t)
      +r = Q.child(True{}, t)
      +a = verify(plan, d, next, prefix, s, cache, all, l)
      +b = verify(plan, d, next, right, s, cache, all, r)
      +left_basis = child_basis(plan, d, stride, prefix, s, cache, all, t, 1n+f, h, False{}, valid)
      +right_basis = child_basis(plan, d, stride, prefix, s, cache, all, t, 1n+f, h, True{}, valid)
      %Equal.sym(T.Table, T.child(False{}, Q.project(1n+f, t)), Q.project(1n+f, l), Q.projected_child(1n+f, False{}, t)) :
        Sigma<&2, &2, T.Good(D.slot(s, 1n+f, h), d, next, prefix, _),
          _ => T.Good(D.slot(s, 1n+f, h), d, next, right, T.child(True{}, Q.project(1n+f, t)))>
      %Equal.sym(T.Table, T.child(True{}, Q.project(1n+f, t)), Q.project(1n+f, r), Q.projected_child(1n+f, True{}, t)) :
        Sigma<&2, &2, T.Good(D.slot(s, 1n+f, h), d, next, prefix, Q.project(1n+f, l)),
          _ => T.Good(D.slot(s, 1n+f, h), d, next, right, _)>
      (step(plan, depth, d, next, prefix, s, cache, all, l, f, h, eq, cert, below, left_basis, K.and_left(a, b, yes), good, base),
       step(plan, depth, d, next, right, s, cache, all, r, f, h, eq, cert, below, right_basis, K.and_right(a, b, yes), good, base))

def cutoff(+h: Nat, +w: Nat, +p: M.Pairing, +owner: Bool, +cache: Lower.Cache, +t: Q.Ranks,
           fits: {F.horizon(0n, h) == True{} : Bool}, base: Lower.Good(cache)) ->
    D.Valid(D.Layout{p, owner, w}, 0n, h, Q.project(0n, t)):
  +s = {D.Layout{p, owner, w} : D.Layout}
  +g = G.graph(w, A.one(), A.zero(), s, cache)
  %Equal.sym(T.Table, Q.project(0n, t), T.Uniform{L.Draw{}}, Q.zero(t)) : D.Valid(s, 0n, h, _)
  %F.boundary(h, g, G.not_true(Nat.is_lt(h, 100n), fits)) : D.Valid(s, 0n, h, _)
  G.iterated(0n, h, w, p, owner, cache, base)

def valid(+depth: Nat, +n: Nat, +h: Nat, +w: Nat, +p: M.Pairing, +owner: Bool, +cache: Lower.Cache, +t: Q.Ranks,
          +eq: {depth == 64n : Nat}, +cert: {S.checked(depth) == True{} : Bool}, +fits: {F.horizon(n, h) == True{} : Bool},
          +ok: {root(Original{}, w, D.Layout{p, owner, w}, cache, t) == True{} : Bool}, +base: Lower.Good(cache)) ->
    D.Valid(D.Layout{p, owner, w}, n, h, Q.project(n, t)):
  match n:
    case 0n: cutoff(h, w, p, owner, cache, t, fits, base)
    case 1n++j:
      +s = {D.Layout{p, owner, w} : D.Layout}
      +below = Nat.is_lt(h, 100n)
      +tail = F.horizon(j, 1n+h)
      step(Original{}, depth, w, A.one(), A.zero(), s, cache, t, t, j, h, eq, cert, K.and_left(below, tail, fits), ok, ok,
        valid(depth, j, 1n+h, w, p, owner, cache, t, eq, cert, K.and_right(below, tail, fits), ok, base), base)

def valid_reflection(+depth: Nat, +n: Nat, +h: Nat, +w: Nat, +p: M.Pairing, +cache: Lower.Cache, +t: Q.Ranks,
                     +eq: {depth == 64n : Nat}, +cert: {S.checked(depth) == True{} : Bool}, +fits: {F.horizon(n, h) == True{} : Bool},
                     +first: {root(Original{}, w, D.Layout{p, True{}, w}, cache, t) == True{} : Bool},
                     +ok: {reflected(w, p, cache, t) == True{} : Bool}, +base: Lower.Good(cache)) ->
    D.Valid(D.Layout{p, False{}, w}, n, h, Q.project(n, t)):
  match n:
    case 0n: cutoff(h, w, p, False{}, cache, t, fits, base)
    case 1n++j:
      +s = {D.Layout{p, False{}, w} : D.Layout}
      +plan = {Reflected{D.Layout{p, True{}, w}} : Plan}
      +below = Nat.is_lt(h, 100n)
      +tail = F.horizon(j, 1n+h)
      step(plan, depth, w, A.one(), A.zero(), s, cache, t, t, j, h, eq, cert, K.and_left(below, tail, fits),
        valid(depth, 1n+j, h, w, p, True{}, cache, t, eq, cert, fits, first, base), ok,
        valid_reflection(depth, j, 1n+h, w, p, cache, t, eq, cert, K.and_right(below, tail, fits), first, ok, base), base)

def accepted(+depth: Nat, +w: Nat, +p: M.Pairing, +owner: Bool, +cache: Lower.Cache, +t: Q.Ranks,
             +ok: {accepts(depth, w, p, owner, cache, t) == True{} : Bool}, base: Lower.Good(cache)) ->
    D.Valid(D.Layout{p, owner, w}, 100n, 0n, Q.project(100n, t)):
  +yes = root(Original{}, w, D.Layout{p, owner, w}, cache, t)
  +size = Nat.is_eq(depth, 64n)
  +checked = size && S.checked(depth)
  +done = K.and_right(yes, checked, ok)
  +eq = Index.clocks_agree(depth, 64n, K.and_left(size, S.checked(depth), done))
  valid(depth, 100n, 0n, w, p, owner, cache, t, eq, K.and_right(size, S.checked(depth), done), {==}, K.and_left(yes, checked, ok), base)

def accepted_reflection(+depth: Nat, +w: Nat, +p: M.Pairing, +cache: Lower.Cache, +t: Q.Ranks,
             +ok: {accepts(depth, w, p, True{}, cache, t) == True{} : Bool},
             other: {reflected(w, p, cache, t) == True{} : Bool}, base: Lower.Good(cache)) ->
    D.Valid(D.Layout{p, False{}, w}, 100n, 0n, Q.project(100n, t)):
  +yes = root(Original{}, w, D.Layout{p, True{}, w}, cache, t)
  +size = Nat.is_eq(depth, 64n)
  +checked = size && S.checked(depth)
  +done = K.and_right(yes, checked, ok)
  +eq = Index.clocks_agree(depth, 64n, K.and_left(size, S.checked(depth), done))
  valid_reflection(depth, 100n, 0n, w, p, cache, t, eq, K.and_right(size, S.checked(depth), done), {==}, K.and_left(yes, checked, ok), other, base)
