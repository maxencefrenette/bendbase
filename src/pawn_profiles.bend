import Base
import ./retrograde_links.bend as Links
import ../laws/laws.bend as L
import ./four_man_graph.bend as D
import ./four_man_layers.bend as G
import ./four_man_value.bend as Four
import ./graph_profiles.bend as Q
import ./clock_profile.bend as P
import ./profile_table.bend as Profile
import ./retrograde_masks.bend as R
import ./array_audit.bend as Audit
import ./array_image.bend as A
import ./pawn_graph.bend as Board
import ./pawn_index.bend as Index
import ./pawn_layers.bend as S
import ./pawn_convergence.bend as F
import ./table_convergence.bend as Fix
import ./wdl_trie.bend as T
import ./king_safety.bend as K
import ./kvk_move.bend as Move

# With one mobile officer a pawn plane fits in memory. Keep its move graph
# for both the reverse traversal and the independent successor check.
def index(~location: @+k:U32 -> U32, g: G.Graph, w: R.Work) -> R.Work:
  Links.index_graph(~location, ~(+c => +s => +p => q => v => R.link(~location, p, q, v)), g, False{}, False{}, 0, 1, w)

def ordered(~location: @+k:U32 -> U32, g: G.Graph, +width: Nat) -> Array<U32>:
  work = index(~location, g, R.allocate(Bool.pick(R.Fields, Nat.is_eq(width, 13n), R.Kings{}, R.First{}), width))
  R.solve(~location, 1024n, 3, False{}, work)

# The paired layout normalizes the pawn to white. Only the side
# with its companion piece needs a second predecessor mask. A move
# outside these fields is still stored explicitly by R.channel.
def mobile(s: Index.Layout) -> Maybe<&2, Bool>:
  match s:
    case Index.WithPiece{pawn, _, owner, _}: Some{Bool.not(Bool.xor(pawn, owner))}
    case _: None{}

def fields(moving: Bool, owner: Maybe<&2, Bool>) -> R.Fields:
  match owner:
    case None{}: R.First{}
    case Some{side}: Bool.pick(R.Fields, Bool.xor(moving, side), R.Kings{}, R.First{})

def halves(g: G.Graph, +owner: Maybe<&2, Bool>) -> R.Work & R.Work:
  Links.halves(~R.plane, ~(+c => +s => +p => q => v => R.link(~R.plane, p, q, v)), g, False{}, False{}, 18n,
    fields(False{}, owner), fields(True{}, owner))

def solve(g: G.Graph, +width: Nat, owner: Maybe<&2, Bool>) -> Array<U32>:
  match width:
    case 19n: R.paired(~R.plane, 1024n, False{}, halves(g, owner))
    case n: ordered(~R.direct, g, n)

# Files are already split across workers. Subdivide the largest planes
# once more, with a separate read-only copy on each branch.
def depth(w: Nat) -> Nat:
  match w:
    case 19n: 1n
    case _: 0n

def inspect(+g: G.Graph, +w: Nat, +owner: Maybe<&2, Bool>) -> Audit.Report:
  Audit.evaluate(w, depth(w), g, solve(g, w, owner))

def proposal(+g: G.Graph, +w: Nat, +owner: Maybe<&2, Bool>) -> Audit.Report:
  match g:
    case G.Outside{}: Audit.Audited{True{}, Q.Rank{P.Drawn{}}}
    case G.Vertex{_, _, _}: inspect(g, w, owner)
    case G.Partition{_, _}: inspect(g, w, owner)

def check(all: Q.Ranks, g: G.Graph, t: Q.Ranks) -> Bool: Audit.reference(all, g, t)

def inspected(+g: G.Graph, +w: Nat, +owner: Maybe<&2, Bool>) -> Audit.Correct(g, inspect(g, w, owner)):
  Audit.correct(w, depth(w), g, solve(g, w, owner), A.image(solve(g, w, owner)))

def proposed(+g: G.Graph, +w: Nat, +owner: Maybe<&2, Bool>) -> Audit.Correct(g, proposal(g, w, owner)):
  match g:
    case G.Outside{}: {==}
    case G.Vertex{_, _, _}: inspected(g, w, owner)
    case G.Partition{_, _}: inspected(g, w, owner)

def indexed(+xs: D.Edges, yes: {Q.supported(xs) == True{} : Bool}) -> {Fix.indexed(xs) == True{} : Bool}:
  match xs:
    case D.End{}: {==}
    case D.Other{_, _, _}: yes
    case D.Wide{_, _}: Empty.absurd({Fix.indexed(xs) == True{} : Bool}, Move.absurd_bool(yes))
    case D.Fixed{_, +r}: indexed(r, yes)
    case D.Indexed{_, +r}: indexed(r, yes)
    case D.TwoKeys{_, _, +r}: indexed(r, yes)
    case D.ThreeKeys{_, _, _, +r}: indexed(r, yes)
    case D.FourKeys{_, _, _, _, +r}: indexed(r, yes)

def node(+n: Nat, +h: Nat, +p: T.Table, +live: Bool, +mate: Bool, +xs: D.Edges, yes: {Q.supported(xs) == True{} : Bool}) ->
    {S.node(h, p, live, mate, xs) == G.node(1n+n, h, p, live, mate, xs) : L.WDL}:
  match live:
    case False{}: {==}
    case True{}: Fix.indexed_values(~Board.fallback, ~Four.layer, 0n, h, n, h, p, xs, L.Loss{}, indexed(xs, yes))

def step(+n: Nat, +h: Nat, +all: Q.Ranks, +g: G.Graph, +t: Q.Ranks, +below: {Nat.is_lt(h, 100n) == True{} : Bool},
    +ok: {check(all, g, t) == True{} : Bool}) -> {S.sweep(h, Q.project(n, all), g) == Q.project(1n+n, t) : T.Table}:
  match g t:
    case G.Outside{} _: Q.checked_node(n, h, all, g, t, below, ok)
    case G.Vertex{+live, +mate, +xs} Q.Rank{+p}:
      +prev = Q.project(n, all)
      +ys = Q.supported(xs)
      yes = K.and_left(ys, Profile.equal(p, Q.result(all, live, mate, xs)), Q.checked_score(all, live, mate, xs, p, ok))
      Equal.trans(T.Table, S.sweep(h, prev, g), G.sweep(1n+n, h, prev, g), Q.project(1n+n, t),
        Equal.cong(L.WDL, T.Table, v => T.Uniform{v}, S.node(h, prev, live, mate, xs), G.node(1n+n, h, prev, live, mate, xs), node(n, h, prev, live, mate, xs, yes)),
        Q.checked_node(n, h, all, g, t, below, ok))
    case G.Vertex{_, _, _} Q.Branch{_, _}: Empty.absurd({S.sweep(h, Q.project(n, all), g) == Q.project(1n+n, t) : T.Table}, Move.absurd_bool(ok))
    case G.Vertex{_, _, _} Q.Quad{_, _, _, _}: Empty.absurd({S.sweep(h, Q.project(n, all), g) == Q.project(1n+n, t) : T.Table}, Move.absurd_bool(ok))
    case G.Partition{+l, +r} _:
      +a = Q.child(False{}, t)
      +b = Q.child(True{}, t)
      +prev = Q.project(n, all)
      +left = check(all, l, a)
      +right = check(all, r, b)
      %Equal.sym(T.Table, S.sweep(h, prev, l), Q.project(1n+n, a), step(n, h, all, l, a, below, K.and_left(left, right, ok))) : {T.join(_, S.sweep(h, prev, r)) == Q.project(1n+n, t) : T.Table}
      %Equal.sym(T.Table, S.sweep(h, prev, r), Q.project(1n+n, b), step(n, h, all, r, b, below, K.and_right(left, right, ok))) : {T.join(Q.project(1n+n, a), _) == Q.project(1n+n, t) : T.Table}
      Q.children(1n+n, t)

def exact(+n: Nat, +h: Nat, +g: G.Graph, +t: Q.Ranks, +ok: {check(t, g, t) == True{} : Bool}, +fits: {S.horizon(n, h) == True{} : Bool}) ->
    {S.layers(n, h, g) == Q.project(n, t) : T.Table}:
  match n:
    case 0n: Equal.sym(T.Table, Q.project(0n, t), T.Uniform{L.Draw{}}, Q.zero(t))
    case 1n++j:
      +under = Nat.is_lt(h, 100n)
      +tail = S.horizon(j, 1n+h)
      +p = Q.project(j, t)
      Equal.trans(T.Table, S.sweep(h, S.layers(j, 1n+h, g), g), S.sweep(h, p, g), Q.project(1n+j, t),
        Equal.cong(T.Table, T.Table, v => S.sweep(h, v, g), S.layers(j, 1n+h, g), p, exact(j, 1n+h, g, t, ok, K.and_right(under, tail, fits))),
        step(j, h, t, g, t, K.and_left(under, tail, fits), ok))

def choose(ok: Bool, n: Nat, h: Nat, g: G.Graph, t: Q.Ranks) -> T.Table:
  match ok:
    case True{}: Q.project(n, t)
    case False{}: F.layers(n, h, g)

def chosen(+ok: Bool, +n: Nat, +h: Nat, +g: G.Graph, +t: Q.Ranks, +eq: {check(t, g, t) && S.horizon(n, h) == ok : Bool}) ->
    {choose(ok, n, h, g, t) == S.layers(n, h, g) : T.Table}:
  match ok:
    case False{}: F.equivalent(n, h, g)
    case True{}: Equal.sym(T.Table, S.layers(n, h, g), Q.project(n, t), exact(n, h, g, t, K.and_left(check(t, g, t), S.horizon(n, h), eq), K.and_right(check(t, g, t), S.horizon(n, h), eq)))

def build(use: Bool, width: Nat, +n: Nat, +h: Nat, +g: G.Graph) -> T.Table:
  match use:
    case True{}:
      +r = proposal(g, width, None{})
      choose(Audit.passed(r) && S.horizon(n, h), n, h, g, Audit.ranks(r))
    case False{}: F.layers(n, h, g)

def layers(+width: Nat, n: Nat, h: Nat, g: G.Graph) -> T.Table:
  build(Nat.is_eq(width, 19n), width, n, h, g)

def built(+use: Bool, +width: Nat, +n: Nat, +h: Nat, +g: G.Graph) -> {build(use, width, n, h, g) == S.layers(n, h, g) : T.Table}:
  match use:
    case True{}:
      +r = proposal(g, width, None{})
      +t = Audit.ranks(r)
      chosen(Audit.passed(r) && S.horizon(n, h), n, h, g, t,
        Equal.cong(Bool, Bool, ok => ok && S.horizon(n, h), check(t, g, t), Audit.passed(r), proposed(g, width, None{})))
    case False{}: F.equivalent(n, h, g)

def equivalent(+width: Nat, +n: Nat, +h: Nat, +g: G.Graph) -> {layers(width, n, h, g) == S.layers(n, h, g) : T.Table}:
  built(Nat.is_eq(width, 19n), width, n, h, g)
