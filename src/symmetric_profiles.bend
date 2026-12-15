import Base
import ./queue_image.bend as Image
import ./array_image.bend as ArrayImage
import ../laws/laws.bend as L
import ./officer_geometry.bend as Geo
import ./officer_atlas.bend as Atlas
import ./board_symmetry.bend as S
import ./square_range.bend as Range
import ./four_man_symmetry.bend as Match
import ./four_man_graph.bend as D
import ./four_man_index.bend as I
import ./four_man_material.bend as M
import ./four_man_queue.bend as Queue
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

def direct(s: D.Layout, k: A.Key) -> Bool: Queue.direct(s, k)

# Work in the stored orientation, even for a color-reflected table.
# Conjugating a transposition by the rank flip exchanges the two axes.
def target(+s: D.Layout, k: A.Key) -> U32:
  match s:
    case D.Layout{p, _, w}:
      I.packed(w, Queue.representative(D.frame(s, k), I.ordered_pair(p)))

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

def vertex(+s: D.Layout, cache: Lower.Cache, +k: A.Key) -> G.Graph:
  G.vertex(s, cache, k, Edges.enabled(s, k))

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

def original(local: Bool, +s: D.Layout, cache: Lower.Cache, +k: A.Key, all: Q.Ranks, t: Q.Ranks) -> Bool:
  match local:
    case True{}: Q.check(all, vertex(s, cache, k), t)
    case False{}: alias(s, k, all, t)

def mirror(on: Bool, s: D.Layout, cache: Lower.Cache, k: A.Key, all: Q.Ranks, t: Q.Ranks) -> Bool:
  match on:
    case True{}: True{}
    case False{}: Q.check(all, vertex(s, cache, k), t)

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

# Read the saved equations in parallel with the proposed profiles. Outside
# stands for an entire subtree with no equations, including alias slots.
def split(+l: G.Graph, +r: G.Graph, +side: Bool) ->
    {G.subtree(side, G.partition(l, r)) == G.subtree(side, G.Partition{l, r}) : G.Graph}:
  match l r side:
    case G.Outside{} G.Outside{} False{}: {==}
    case G.Outside{} G.Outside{} True{}: {==}
    case G.Outside{} G.Vertex{_, _, _} _: {==}
    case G.Outside{} G.Partition{_, _} _: {==}
    case G.Vertex{_, _, _} _ _: {==}
    case G.Partition{_, _} _ _: {==}

# The skipped branch is only a hint. Verify every reuse and, for any
# directly checked slot in that branch, prove it is an unused address.
def saved(omit: Bool, here: Bool, +s: D.Layout, +k: A.Key, all: Q.Ranks, t: Q.Ranks, g: G.Graph) -> Bool:
  match omit here:
    case _ False{}: alias(s, k, all, t)
    case False{} True{}: Q.check(all, g, t)
    case True{} True{}: Bool.not(D.candidates(s, k)) && Q.check(all, G.Outside{}, t)

def cached(+omit: Bool, n: Nat, +bit: A.Key, +k: A.Key, +s: D.Layout, +all: Q.Ranks, +t: Q.Ranks, +g: G.Graph) -> Bool:
  match n:
    case 0n: saved(omit, direct(s, k), s, k, all, t, g)
    case 1n++d:
      +next = A.double(bit)
      a b = cached(omit, d, next, k, s, all, Q.child(False{}, t), G.subtree(False{}, g)) cached(omit, d, next, A.combine(k, bit), s, all, Q.child(True{}, t), G.subtree(True{}, g))
      a && b

def unused(+s: D.Layout, +cache: Lower.Cache, +k: A.Key, no: {D.candidates(s, k) == False{} : Bool}) ->
    {vertex(s, cache, k) == G.Outside{} : G.Graph}:
  %Equal.sym(Bool, Edges.enabled(s, k), Edges.usable(D.candidates(s, k), u => Edges.position(s, k)), Edges.active(s, k)) :
    {G.vertex(s, cache, k, _) == G.Outside{} : G.Graph}
  %Equal.sym(Bool, D.candidates(s, k), False{}, no) :
    {G.vertex(s, cache, k, Edges.usable(_, u => Edges.position(s, k))) == G.Outside{} : G.Graph}
  {==}

def saved_exact(+omit: Bool, +here: Bool, +s: D.Layout, +cache: Lower.Cache, +bit: A.Key, +k: A.Key, +all: Q.Ranks, +t: Q.Ranks,
                +yes: {saved(omit, here, s, k, all, t, Queue.block(omit, 0n, bit, k, s, cache)) == True{} : Bool}) ->
    {original(here, s, cache, k, all, t) == True{} : Bool}:
  match omit here:
    case _ False{}: yes
    case False{} True{}: yes
    case True{} True{}:
      +a = Bool.not(D.candidates(s, k))
      +b = Q.check(all, G.Outside{}, t)
      %Equal.sym(G.Graph, vertex(s, cache, k), G.Outside{}, unused(s, cache, k, K.not_true(D.candidates(s, k), K.and_left(a, b, yes)))) :
        {Q.check(all, _, t) == True{} : Bool}
      K.and_right(a, b, yes)

def part(+omit: Bool, +right: Bool, +n: Nat, +bit: A.Key, +k: A.Key, +s: D.Layout, +cache: Lower.Cache) ->
    {G.subtree(right, Queue.block(omit, 1n+n, bit, k, s, cache)) ==
     Queue.block(omit, n, A.double(bit), T.next_prefix(right, bit, k), s, cache) : G.Graph}:
  match omit right:
    case True{} False{}: {==}
    case True{} True{}: {==}
    case False{} False{}: split(G.graph(n, A.double(bit), k, s, cache), G.graph(n, A.double(bit), A.combine(k, bit), s, cache), False{})
    case False{} True{}: split(G.graph(n, A.double(bit), k, s, cache), G.graph(n, A.double(bit), A.combine(k, bit), s, cache), True{})

def transfer(+omit: Bool, +n: Nat, +bit: A.Key, +k: A.Key, +s: D.Layout, +all: Q.Ranks, +t: Q.Ranks, +g: G.Graph, +h: G.Graph,
             eq: {g == h : G.Graph}, yes: {cached(omit, n, bit, k, s, all, t, g) == True{} : Bool}) ->
    {cached(omit, n, bit, k, s, all, t, h) == True{} : Bool}:
  %eq : {cached(omit, n, bit, k, s, all, t, _) == True{} : Bool}
  yes

def cached_sound(+omit: Bool, +n: Nat, +bit: A.Key, +k: A.Key, +s: D.Layout, +cache: Lower.Cache, +all: Q.Ranks, +t: Q.Ranks,
                 +yes: {cached(omit, n, bit, k, s, all, t, Queue.block(omit, n, bit, k, s, cache)) == True{} : Bool}) ->
    {verify(Original{}, n, bit, k, s, cache, all, t) == True{} : Bool}:
  match n:
    case 0n: saved_exact(omit, direct(s, k), s, cache, bit, k, all, t, yes)
    case 1n++d:
      +next = A.double(bit)
      +j = A.combine(k, bit)
      +l = Q.child(False{}, t)
      +r = Q.child(True{}, t)
      +g = Queue.block(omit, 1n+d, bit, k, s, cache)
      +a = cached(omit, d, next, k, s, all, l, G.subtree(False{}, g))
      +b = cached(omit, d, next, j, s, all, r, G.subtree(True{}, g))
      +gl = Queue.block(omit, d, next, k, s, cache)
      +gr = Queue.block(omit, d, next, j, s, cache)
      Range.holds(verify(Original{}, d, next, k, s, cache, all, l), verify(Original{}, d, next, j, s, cache, all, r),
        cached_sound(omit, d, next, k, s, cache, all, l, transfer(omit, d, next, k, s, all, l, G.subtree(False{}, g), gl, part(omit, False{}, d, bit, k, s, cache), K.and_left(a, b, yes))),
        cached_sound(omit, d, next, j, s, cache, all, r, transfer(omit, d, next, j, s, all, r, G.subtree(True{}, g), gr, part(omit, True{}, d, bit, k, s, cache), K.and_right(a, b, yes))))

def confirm(ok: Bool, n: Nat, bit: A.Key, k: A.Key, s: D.Layout, cache: Lower.Cache, all: Q.Ranks, t: Q.Ranks) -> Bool:
  match ok:
    case True{}: True{}
    case False{}: verify(Original{}, n, bit, k, s, cache, all, t)

def confirmed(+ok: Bool, +omit: Bool, +n: Nat, +bit: A.Key, +k: A.Key, +s: D.Layout, +cache: Lower.Cache, +all: Q.Ranks, +t: Q.Ranks,
              eq: {cached(omit, n, bit, k, s, all, t, Queue.block(omit, n, bit, k, s, cache)) == ok : Bool}) ->
    {confirm(ok, n, bit, k, s, cache, all, t) == verify(Original{}, n, bit, k, s, cache, all, t) : Bool}:
  match ok:
    case False{}: {==}
    case True{}: Equal.sym(Bool, verify(Original{}, n, bit, k, s, cache, all, t), True{}, cached_sound(omit, n, bit, k, s, cache, all, t, eq))

# For a whole omitted region, check the numeric location instead of
# fetching each reflected clock profile from the expanded trie.
def label(+s: D.Layout, k: A.Key) -> U32: Image.location(s, k, Image.sort(s))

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

def same_location(+s: D.Layout, +k: A.Key, +j: U32, +m: ArrayImage.Snapshot,
                  aligned: {eligible(s, k, j) == True{} : Bool},
                  same_key: {U32.is_eq(label(s, k), label(s, D.slot_address(s, A.small(j)))) == True{} : Bool}) ->
    {Profile.equal(Image.value(s, k, Image.sort(s), m), Q.lookup(Image.all(s, m), j)) == True{} : Bool}:
  +a = D.slot_address(s, A.small(j))
  +v = Image.value(s, k, Image.sort(s), m)
  +f = transform(s, k)
  +eq = K.and_right(direct(s, a), Match.eligible(f, False{}, s, s, k, a), aligned)
  %Equal.sym(P.Profile, Q.lookup(Image.all(s, m), j), Image.value(s, a, Image.sort(s), m), Image.read(s, m, j)) :
    {Profile.equal(v, _) == True{} : Bool}
  %Match.same_candidates(f, False{}, s, s, k, a, eq) : {Profile.equal(v, Image.select(_, m, label(s, a))) == True{} : Bool}
  %Move.eq_u32(label(s, k), label(s, a), same_key) : {Profile.equal(v, Image.select(D.candidates(s, k), m, _)) == True{} : Bool}
  equal_self(v)

def mirrored(+s: D.Layout, +k: A.Key, +m: ArrayImage.Snapshot, +ok: {coincident(s, k, target(s, k)) == True{} : Bool}) ->
    {alias(s, k, Image.all(s, m), Q.Rank{Image.value(s, k, Image.sort(s), m)}) == True{} : Bool}:
  +j = target(s, k)
  +on = eligible(s, k, j)
  +test = U32.is_eq(label(s, k), label(s, D.slot_address(s, A.small(j))))
  +v = Image.value(s, k, Image.sort(s), m)
  +yes = K.and_left(on, test, ok)
  Range.holds(on, Profile.equal(v, Q.lookup(Image.all(s, m), j)), yes, same_location(s, k, j, m, yes, K.and_right(on, test, ok)))

def blank(+s: D.Layout, +k: A.Key, +m: ArrayImage.Snapshot, +ok: {Bool.not(D.candidates(s, k)) == True{} : Bool}) ->
    {Bool.not(D.candidates(s, k)) && Q.check(Image.all(s, m), G.Outside{}, Q.Rank{Image.value(s, k, Image.sort(s), m)}) == True{} : Bool}:
  %Equal.sym(Bool, D.candidates(s, k), False{}, K.not_true(D.candidates(s, k), ok)) :
    {Bool.not(_) && Q.check(Image.all(s, m), G.Outside{}, Q.Rank{Image.select(_, m, label(s, k))}) == True{} : Bool}
  {==}

def short_leaf(+here: Bool, +q: Nat, +bit: A.Key, +s: D.Layout, +k: A.Key, +m: ArrayImage.Snapshot,
               yes: {fast(here, s, k) == True{} : Bool}) ->
    {saved(True{}, here, s, k, Image.all(s, m), Image.frozen(q, 0n, bit, k, s, m), G.Outside{}) == True{} : Bool}:
  match here:
    case False{}:
      +v = Image.value(s, k, Image.sort(s), m)
      %Equal.sym(Q.Ranks, Q.prefix(q, Q.Rank{v}), Q.Rank{v}, Image.constant(q, v)) :
        {alias(s, k, Image.all(s, m), _) == True{} : Bool}
      mirrored(s, k, m, yes)
    case True{}:
      +v = Image.value(s, k, Image.sort(s), m)
      %Equal.sym(Q.Ranks, Q.prefix(q, Q.Rank{v}), Q.Rank{v}, Image.constant(q, v)) :
        {saved(True{}, True{}, s, k, Image.all(s, m), _, G.Outside{}) == True{} : Bool}
      blank(s, k, m, yes)

def ready_sound(+n: Nat, +q: Nat, +bit: A.Key, +k: A.Key, +s: D.Layout, +m: ArrayImage.Snapshot,
                +yes: {ready(n, bit, k, s) == True{} : Bool}) ->
    {cached(True{}, n, bit, k, s, Image.all(s, m), Image.frozen(q, n, bit, k, s, m), G.Outside{}) == True{} : Bool}:
  match n:
    case 0n: short_leaf(direct(s, k), q, bit, s, k, m, yes)
    case 1n++d:
      +next = A.double(bit)
      +j = A.combine(k, bit)
      +all = Image.all(s, m)
      +t = Image.frozen(q, n, bit, k, s, m)
      +prev = Image.before(q)
      +x = Image.frozen(prev, d, next, k, s, m)
      +y = Image.frozen(prev, d, next, j, s, m)
      +a = ready(d, next, k, s)
      +b = ready(d, next, j, s)
      %Equal.sym(Q.Ranks, Q.child(False{}, t), x, Image.subtree(False{}, q, d, bit, k, s, m)) :
        {cached(True{}, d, next, k, s, all, _, G.Outside{}) && cached(True{}, d, next, j, s, all, Q.child(True{}, t), G.Outside{}) == True{} : Bool}
      %Equal.sym(Q.Ranks, Q.child(True{}, t), y, Image.subtree(True{}, q, d, bit, k, s, m)) :
        {cached(True{}, d, next, k, s, all, x, G.Outside{}) && cached(True{}, d, next, j, s, all, _, G.Outside{}) == True{} : Bool}
      Range.holds(cached(True{}, d, next, k, s, all, x, G.Outside{}), cached(True{}, d, next, j, s, all, y, G.Outside{}),
        ready_sound(d, prev, next, k, s, m, K.and_left(a, b, yes)), ready_sound(d, prev, next, j, s, m, K.and_right(a, b, yes)))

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
    case 0n: common_leaf(p, w, k, yes)
    case 1n++d:
      +next = A.double(bit)
      +j = A.combine(k, bit)
      +s = Geo.home(p, w)
      +a = Atlas.block(False{}, I.ordered_pair(p), w, d, next, k)
      +b = Atlas.block(False{}, I.ordered_pair(p), w, d, next, j)
      Range.holds(ready(d, next, k, s), ready(d, next, j, s),
        common(d, next, k, p, w, K.and_left(a, b, yes)), common(d, next, j, p, w, K.and_right(a, b, yes)))

def white(s: D.Layout) -> Bool:
  match s:
    case D.Layout{_, owner, _}: owner

def covered(+e: Bool, +s: D.Layout, +low: Nat, +n: Nat, +bit: A.Key, +k: A.Key) -> Data:
  Atlas.Valid(e, Atlas.verify(False{}, Image.sort(s), Image.width(s), low, n, bit, k))

def shared_block(+s: D.Layout, +n: Nat, +bit: A.Key, +k: A.Key,
    yes: {white(s) == True{} : Bool},
    ok: {Atlas.block(False{}, Image.sort(s), Image.width(s), n, bit, k) == True{} : Bool}) ->
    {ready(n, bit, k, s) == True{} : Bool}:
  match s:
    case D.Layout{+p, True{}, +w}: common(n, bit, k, p, w, ok)
    case D.Layout{_, False{}, _}: Empty.absurd({ready(n, bit, k, s) == True{} : Bool}, Move.absurd_bool(yes))

def prepared(omit: Bool, n: Nat, bit: A.Key, k: A.Key, s: D.Layout, all: Q.Ranks, t: Q.Ranks, g: G.Graph) -> Bool:
  match omit:
    case False{}: cached(False{}, n, bit, k, s, all, t, g)
    case True{}: ready(n, bit, k, s)

def block_sound(+ok: Bool, +omit: Bool, +q: Nat, +n: Nat, +bit: A.Key, +k: A.Key, +s: D.Layout, +cache: Lower.Cache, +m: ArrayImage.Snapshot,
     eq: {prepared(omit, n, bit, k, s, Image.all(s, m), Image.frozen(q, n, bit, k, s, m), Queue.block(omit, n, bit, k, s, cache)) == ok : Bool}) ->
    {confirm(ok, n, bit, k, s, cache, Image.all(s, m), Image.frozen(q, n, bit, k, s, m)) ==
       verify(Original{}, n, bit, k, s, cache, Image.all(s, m), Image.frozen(q, n, bit, k, s, m)) : Bool}:
  match ok omit:
    case False{} _: {==}
    case True{} False{}: confirmed(ok, omit, n, bit, k, s, cache, Image.all(s, m), Image.frozen(q, n, bit, k, s, m), eq)
    case True{} True{}: confirmed(ok, omit, n, bit, k, s, cache, Image.all(s, m), Image.frozen(q, n, bit, k, s, m),
      ready_sound(n, q, bit, k, s, m, eq))

def shortcut(enabled: Bool, omit: Bool, n: Nat, bit: A.Key, k: A.Key, s: D.Layout, all: Q.Ranks, t: Q.Ranks, g: G.Graph) -> Bool:
  match enabled omit:
    case True{} True{}: True{}
    case _ _: prepared(omit, n, bit, k, s, all, t, g)

def accelerated(+e: Bool, +omit: Bool, +n: Nat, +bit: A.Key, +k: A.Key, +s: D.Layout, +all: Q.Ranks, +t: Q.Ranks, +g: G.Graph,
    owner: Atlas.Valid(e, white(s)), valid: Atlas.Valid(e, Atlas.check(omit, False{}, Image.sort(s), Image.width(s), n, bit, k))) ->
    {prepared(omit, n, bit, k, s, all, t, g) == shortcut(e, omit, n, bit, k, s, all, t, g) : Bool}:
  match e omit:
    case True{} True{}: shared_block(s, n, bit, k, owner, valid)
    case True{} False{}: {==}
    case False{} _: {==}

def regions(+e: Bool, low: Nat, +n: Nat, +bit: A.Key, +k: A.Key, +s: D.Layout, +cache: Lower.Cache, +all: Q.Ranks, +t: Q.Ranks, +g: G.Graph) -> Bool:
  match low n:
    case 0n _: confirm(shortcut(e, Queue.skip(n, k), n, bit, k, s, all, t, g), n, bit, k, s, cache, all, t)
    case 1n+_ 0n: check(Original{}, s, cache, k, all, t)
    case 1n++i 1n++d:
      +next = A.double(bit)
      a b = regions(e, i, d, next, k, s, cache, all, Q.child(False{}, t), G.subtree(False{}, g)) regions(e, i, d, next, A.combine(k, bit), s, cache, all, Q.child(True{}, t), G.subtree(True{}, g))
      a && b

def regions_exact(+e: Bool, +low: Nat, +n: Nat, +bit: A.Key, +k: A.Key, +s: D.Layout, +cache: Lower.Cache,
                  +q: Nat, +m: ArrayImage.Snapshot, +t: Q.Ranks, +local: {t == Image.frozen(q, n, bit, k, s, m) : Q.Ranks},
                  +owner: Atlas.Valid(e, white(s)), +valid: covered(e, s, low, n, bit, k)) ->
    {regions(e, low, n, bit, k, s, cache, Image.all(s, m), t, Queue.grid(low, n, bit, k, s, cache)) ==
     verify(Original{}, n, bit, k, s, cache, Image.all(s, m), t) : Bool}:
  match low n:
    case 0n _:
      +skip = Queue.skip(n, k)
      +u = Image.frozen(q, n, bit, k, s, m)
      +all = Image.all(s, m)
      +ok = shortcut(e, skip, n, bit, k, s, all, u, Queue.block(skip, n, bit, k, s, cache))
      %Equal.sym(Q.Ranks, t, u, local) :
        {regions(e, 0n, n, bit, k, s, cache, all, _, Queue.grid(0n, n, bit, k, s, cache)) == verify(Original{}, n, bit, k, s, cache, all, _) : Bool}
      block_sound(ok, skip, q, n, bit, k, s, cache, m,
        accelerated(e, skip, n, bit, k, s, all, u, Queue.block(skip, n, bit, k, s, cache), owner, valid))
    case 1n+_ 0n: {==}
    case 1n++i 1n++d:
      +all = Image.all(s, m)
      +q1 = Image.before(q)
      +left_id = Image.descended(False{}, q, d, bit, k, s, m, t, local)
      +right_id = Image.descended(True{}, q, d, bit, k, s, m, t, local)
      +next = A.double(bit)
      +j = A.combine(k, bit)
      +x = Atlas.verify(False{}, Image.sort(s), Image.width(s), i, d, next, k)
      +y = Atlas.verify(False{}, Image.sort(s), Image.width(s), i, d, next, j)
      +l = Q.child(False{}, t)
      +r = Q.child(True{}, t)
      +a = Queue.grid(i, d, next, k, s, cache)
      +b = Queue.grid(i, d, next, j, s, cache)
      +g = G.partition(a, b)
      +v = verify(Original{}, 1n+d, bit, k, s, cache, all, t)
      left = split(a, b, False{})
      right = split(a, b, True{})
      %Equal.sym(G.Graph, G.subtree(False{}, g), a, left) : {regions(e, i, d, next, k, s, cache, all, l, _) && regions(e, i, d, next, j, s, cache, all, r, G.subtree(True{}, g)) == v : Bool}
      %Equal.sym(G.Graph, G.subtree(True{}, g), b, right) : {regions(e, i, d, next, k, s, cache, all, l, a) && regions(e, i, d, next, j, s, cache, all, r, _) == v : Bool}
      %Equal.sym(Bool, regions(e, i, d, next, k, s, cache, all, l, a), verify(Original{}, d, next, k, s, cache, all, l), regions_exact(e, i, d, next, k, s, cache, q1, m, l, left_id, owner, Atlas.left(e, x, y, valid))) :
        {_ && regions(e, i, d, next, j, s, cache, all, r, b) == v : Bool}
      %Equal.sym(Bool, regions(e, i, d, next, j, s, cache, all, r, b), verify(Original{}, d, next, j, s, cache, all, r), regions_exact(e, i, d, next, j, s, cache, q1, m, r, right_id, owner, Atlas.right(e, x, y, valid))) :
        {verify(Original{}, d, next, k, s, cache, all, l) && _ == v : Bool}
      {==}

def certify(+e: Bool, +depth: Nat, +w: Nat, p: M.Pairing, owner: Bool, cache: Lower.Cache, +t: Q.Ranks, g: G.Graph) -> Bool:
  regions(e, 13n, w, A.one(), A.zero(), D.Layout{p, owner, w}, cache, t, t, g) && (Nat.is_eq(depth, 64n) && S.checked(depth))

def certified_image(+e: Bool, +depth: Nat, +w: Nat, +p: M.Pairing, +owner: Bool, +cache: Lower.Cache, +m: ArrayImage.Snapshot,
    owns: Atlas.Valid(e, owner), sure: Atlas.Valid(e, Atlas.group(False{}, I.ordered_pair(p), w))) ->
    {accepts(depth, w, p, owner, cache, Image.all(D.Layout{p, owner, w}, m)) == certify(e, depth, w, p, owner, cache, Image.all(D.Layout{p, owner, w}, m), Queue.graph(w, p, owner, cache)) : Bool}:
  +s = {D.Layout{p, owner, w} : D.Layout}
  +t = Image.all(s, m)
  +g = Queue.grid(13n, w, A.one(), A.zero(), s, cache)
  %Equal.sym(G.Graph, Queue.graph(w, p, owner, cache), g, Queue.prepared(Nat.min(w, 6n), 13n, w, A.one(), A.zero(), s, cache)) :
    {accepts(depth, w, p, owner, cache, t) == certify(e, depth, w, p, owner, cache, t, _) : Bool}
  %regions_exact(e, 13n, w, A.one(), A.zero(), s, cache, 18n, m, t, {==}, owns, sure) :
    {_ && (Nat.is_eq(depth, 64n) && S.checked(depth)) == certify(e, depth, w, p, owner, cache, t, g) : Bool}
  {==}

def certified(+e: Bool, +depth: Nat, +w: Nat, +p: M.Pairing, +owner: Bool, +cache: Lower.Cache, +t: Q.Ranks,
              image: Image.Valid(D.Layout{p, owner, w}, t), owns: Atlas.Valid(e, owner),
              sure: Atlas.Valid(e, Atlas.group(False{}, I.ordered_pair(p), w))) ->
    {accepts(depth, w, p, owner, cache, t) == certify(e, depth, w, p, owner, cache, t, Queue.graph(w, p, owner, cache)) : Bool}:
  (+m, eq) = image
  %Equal.sym(Q.Ranks, t, Image.all(D.Layout{p, owner, w}, m), eq) :
    {accepts(depth, w, p, owner, cache, _) == certify(e, depth, w, p, owner, cache, _, Queue.graph(w, p, owner, cache)) : Bool}
  certified_image(e, depth, w, p, owner, cache, m, owns, sure)

def reflected(+w: Nat, +p: M.Pairing, cache: Lower.Cache, t: Q.Ranks) -> Bool:
  root(Reflected{D.Layout{p, True{}, w}}, w, D.Layout{p, False{}, w}, cache, t)

# Following a key through a successful check gives a certificate for its
# actual decoded address. Requiring direct verification here rules out
# both cycles and chains of unchecked aliases.
def at_leaf(+all: Q.Ranks, +g: G.Graph, +t: Q.Ranks, +j: U32,
            ok: {Q.check(all, g, t) == True{} : Bool}) ->
    {Q.check(all, g, Q.Rank{Q.lookup(t, j)}) == True{} : Bool}:
  match g t:
    case G.Outside{} Q.Rank{_}: ok
    case G.Vertex{_, _, _} Q.Rank{_}: ok
    case G.Partition{_, _} Q.Rank{_}: ok
    case G.Outside{} Q.Branch{_, _}: Empty.absurd({Q.check(all, g, Q.Rank{Q.lookup(t, j)}) == True{} : Bool}, Move.absurd_bool(ok))
    case G.Outside{} Q.Quad{_, _, _, _}: Empty.absurd({Q.check(all, g, Q.Rank{Q.lookup(t, j)}) == True{} : Bool}, Move.absurd_bool(ok))
    case G.Vertex{_, _, _} Q.Branch{_, _}: Empty.absurd({Q.check(all, g, Q.Rank{Q.lookup(t, j)}) == True{} : Bool}, Move.absurd_bool(ok))
    case G.Vertex{_, _, _} Q.Quad{_, _, _, _}: Empty.absurd({Q.check(all, g, Q.Rank{Q.lookup(t, j)}) == True{} : Bool}, Move.absurd_bool(ok))
    case G.Partition{_, _} Q.Branch{_, _}: Empty.absurd({Q.check(all, g, Q.Rank{Q.lookup(t, j)}) == True{} : Bool}, Move.absurd_bool(ok))
    case G.Partition{_, _} Q.Quad{_, _, _, _}: Empty.absurd({Q.check(all, g, Q.Rank{Q.lookup(t, j)}) == True{} : Bool}, Move.absurd_bool(ok))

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
                here: {direct(s, k) == True{} : Bool}) -> {Q.check(all, vertex(s, cache, k), t) == True{} : Bool}:
  %here : {original(_, s, cache, k, all, t) == True{} : Bool}
  ok

def follow(+n: Nat, +stride: A.Key, +prefix: A.Key, +s: D.Layout, +cache: Lower.Cache, +all: Q.Ranks, +t: Q.Ranks, +j: U32,
           ok: {verify(Original{}, n, stride, prefix, s, cache, all, t) == True{} : Bool},
           here: {direct(s, T.address(n, stride, prefix, A.small(j))) == True{} : Bool}) ->
    {Q.check(all, vertex(s, cache, T.address(n, stride, prefix, A.small(j))), Q.Rank{Q.lookup(t, j)}) == True{} : Bool}:
  match n:
    case 0n: at_leaf(all, vertex(s, cache, prefix), t, j, local_check(s, cache, prefix, all, t, ok, here))
    case 1n++d:
      +high = Q.bit(j)
      +next = A.double(stride)
      +base = T.next_prefix(high, stride, prefix)
      +sub = Q.child(high, t)
      +key = U32.shr(j)
      +a = T.address(d, next, base, A.small(key))
      %Equal.sym(P.Profile, Q.lookup(t, j), Q.lookup(sub, key), Q.next_lookup(j, high, t)) :
        {Q.check(all, vertex(s, cache, a), Q.Rank{_}) == True{} : Bool}
      follow(d, next, base, s, cache, all, sub, key, branch(high, d, stride, prefix, s, cache, all, t, ok), here)

def width(s: D.Layout) -> Nat:
  match s:
    case D.Layout{_, _, w}: w

def found(+s: D.Layout, +cache: Lower.Cache, +all: Q.Ranks, +j: U32,
          ok: {root(Original{}, width(s), s, cache, all) == True{} : Bool},
          here: {direct(s, D.address(s, A.small(j))) == True{} : Bool}) ->
    {Q.check(all, vertex(s, cache, D.address(s, A.small(j))), Q.Rank{Q.lookup(all, j)}) == True{} : Bool}:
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
            ok: {Q.check(all, vertex(s, cache, k), t) == True{} : Bool},
            good: D.Valid(s, n, 1n+h, Q.project(n, all)), base: Lower.Good(cache)) ->
    {Q.project(1n+n, t) == T.Uniform{D.slot(s, 1n+n, h, k)} : T.Table}:
  +v = vertex(s, cache, k)
  %Q.checked_node(n, h, all, v, t, below, ok) : {_ == T.Uniform{D.slot(s, 1n+n, h, k)} : T.Table}
  G.vertex_correct(Edges.enabled(s, k), s, cache, k, 1n+n, h, Q.project(n, all),
    Equal.sym(Bool, Edges.enabled(s, k), D.enabled(s, k), Edges.enabled_exact(s, k)), good, base)

def reused(+depth: Nat, +n: Nat, +h: Nat, +s: D.Layout, +cache: Lower.Cache, +k: A.Key, +all: Q.Ranks, +t: Q.Ranks, +j: U32,
           eq: {depth == 64n : Nat}, cert: {S.checked(depth) == True{} : Bool},
           below: {Nat.is_lt(h, 100n) == True{} : Bool}, whole: {root(Original{}, width(s), s, cache, all) == True{} : Bool},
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
  checked(n, h, s, cache, a, all, other, below, at, good, base)

def original_ok(+local: Bool, +depth: Nat, +n: Nat, +h: Nat, +s: D.Layout, +cache: Lower.Cache, +k: A.Key, +all: Q.Ranks, +t: Q.Ranks,
                eq: {depth == 64n : Nat}, cert: {S.checked(depth) == True{} : Bool},
                below: {Nat.is_lt(h, 100n) == True{} : Bool}, whole: {root(Original{}, width(s), s, cache, all) == True{} : Bool},
                +yes: {original(local, s, cache, k, all, t) == True{} : Bool},
                good: D.Valid(s, n, 1n+h, Q.project(n, all)), base: Lower.Good(cache)) ->
    {Q.project(1n+n, t) == T.Uniform{D.slot(s, 1n+n, h, k)} : T.Table}:
  match local:
    case True{}: checked(n, h, s, cache, k, all, t, below, yes, good, base)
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
