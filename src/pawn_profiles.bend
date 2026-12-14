import Base
import ../laws/laws.bend as L
import ./four_man_graph.bend as D
import ./four_man_layers.bend as G
import ./four_man_value.bend as Four
import ./graph_profiles.bend as Q
import ./clock_profile.bend as P
import ./profile_table.bend as Profile
import ./retrograde.bend as R
import ./rank_array.bend as Ranks
import ./pawn_graph.bend as Board
import ./pawn_layers.bend as S
import ./pawn_convergence.bend as F
import ./table_convergence.bend as Fix
import ./wdl_trie.bend as T
import ./king_safety.bend as K
import ./kvk_move.bend as Move

# With one mobile officer a pawn plane fits in memory. Keep its move graph
# for both the reverse traversal and the independent successor check.
def link(+child: U32, parent: U32, w: R.Work) -> R.Work:
  match w:
    case R.Work{p, c, a, q}: R.Work{R.link(p, child, parent), c, a, q}

def edges(xs: D.Edges, +k: U32, +n: U32, win: Bool, work: R.Work) -> R.Work:
  match xs:
    case D.End{}: R.seed(k, n, win, work)
    case D.Fixed{L.Loss{}, r}: edges(r, k, n, True{}, work)
    case D.Fixed{L.Win{}, r}: edges(r, k, n, win, work)
    case D.Fixed{L.Draw{}, r}: edges(r, k, U32.inc(n), win, work)
    case D.Other{_, _, r}: edges(r, k, U32.inc(n), win, work)
    case D.Wide{_, r}: edges(r, k, U32.inc(n), win, work)
    case D.Indexed{a, r}: edges(r, k, U32.inc(n), win, link(a, k, work))
    case D.TwoKeys{a, b, r}: edges(r, k, U32.add(n, 2), win, link(b, k, link(a, k, work)))
    case D.ThreeKeys{a, b, c, r}: edges(r, k, U32.add(n, 3), win, link(c, k, link(b, k, link(a, k, work))))
    case D.FourKeys{a, b, c, d, r}: edges(r, k, U32.add(n, 4), win, link(d, k, link(c, k, link(b, k, link(a, k, work)))))

def index(g: G.Graph, +bit: U32, +k: U32, w: R.Work) -> R.Work:
  match g:
    case G.Outside{}: w
    case G.Vertex{False{}, False{}, _}: w
    case G.Vertex{False{}, True{}, _}: R.label(k, 2, w)
    case G.Vertex{True{}, _, xs}: edges(xs, k, 0, False{}, w)
    case G.Partition{l, r}:
      +next = U32.shl(bit)
      index(r, next, U32.or(k, bit), index(l, next, k, w))

def freeze(g: G.Graph, +bit: U32, +k: U32, a: Array<U32>) -> Array<U32> & Q.Ranks:
  match g:
    case G.Outside{}: (a, Q.Rank{P.Drawn{}})
    case G.Vertex{_, _, _}: Ranks.rank(Array.get(U32, a, k))
    case G.Partition{l, r}:
      +next = U32.shl(bit)
      Ranks.then_right(freeze(l, next, k, a), b => left => Ranks.joined(left, freeze(r, next, U32.or(k, bit), b)))

def collect(+g: G.Graph, width: Nat) -> Q.Ranks:
  Ranks.finish(freeze(g, 1, 0, R.solve(1024n, 3, index(g, 1, 0, R.start(width)))))

def proposal(+g: G.Graph, width: Nat) -> Q.Ranks:
  match g:
    case G.Outside{}: Q.Rank{P.Drawn{}}
    case G.Vertex{_, _, _}: collect(g, width)
    case G.Partition{_, _}: collect(g, width)

def check(+all: Q.Ranks, g: G.Graph, +t: Q.Ranks) -> Bool:
  match g:
    case G.Partition{l, r}:
      a b = check(all, l, Q.child(False{}, t)) check(all, r, Q.child(True{}, t))
      a && b
    case leaf: Q.check(all, leaf, t)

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
      yes = K.and_left(ys, Profile.equal(p, Q.result(all, live, mate, xs)), ok)
      Equal.trans(T.Table, S.sweep(h, prev, g), G.sweep(1n+n, h, prev, g), Q.project(1n+n, t),
        Equal.cong(L.WDL, T.Table, v => T.Uniform{v}, S.node(h, prev, live, mate, xs), G.node(1n+n, h, prev, live, mate, xs), node(n, h, prev, live, mate, xs, yes)),
        Q.checked_node(n, h, all, g, t, below, ok))
    case G.Vertex{_, _, _} Q.Branch{_, _}: Empty.absurd({S.sweep(h, Q.project(n, all), g) == Q.project(1n+n, t) : T.Table}, Move.absurd_bool(ok))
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
      +t = proposal(g, width)
      choose(check(t, g, t) && S.horizon(n, h), n, h, g, t)
    case False{}: F.layers(n, h, g)

def layers(+width: Nat, n: Nat, h: Nat, g: G.Graph) -> T.Table:
  build(Nat.is_eq(width, 19n), width, n, h, g)

def built(+use: Bool, +width: Nat, +n: Nat, +h: Nat, +g: G.Graph) -> {build(use, width, n, h, g) == S.layers(n, h, g) : T.Table}:
  match use:
    case True{}:
      +t = proposal(g, width)
      chosen(check(t, g, t) && S.horizon(n, h), n, h, g, t, {==})
    case False{}: F.equivalent(n, h, g)

def equivalent(+width: Nat, +n: Nat, +h: Nat, +g: G.Graph) -> {layers(width, n, h, g) == S.layers(n, h, g) : T.Table}:
  built(Nat.is_eq(width, 19n), width, n, h, g)
