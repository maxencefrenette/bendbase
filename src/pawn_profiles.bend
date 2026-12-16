import Base
import ../laws/laws.bend as L
import ./four_man_graph.bend as D
import ./four_man_layers.bend as G
import ./four_man_value.bend as Four
import ./graph_profiles.bend as Q
import ./profile_table.bend as Profile
import ./array_audit.bend as Audit
import ./pawn_graph.bend as Board
import ./pawn_layers.bend as S
import ./table_convergence.bend as Fix
import ./wdl_trie.bend as T
import ./king_safety.bend as K
import ./kvk_move.bend as Move

def check(all: Q.Ranks, g: G.Graph, t: Q.Ranks) -> Bool: Audit.reference(all, g, t)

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
