import Base
import ../laws/laws.bend as L
import ./pawn_layers.bend as S
import ./three_man_value.bend as ThreeV
import ./pawn_graph.bend as D
import ./four_man_graph.bend as F
import ./four_man_layers.bend as G
import ./wdl_trie.bend as T
import ./king_safety.bend as K

import ./table_convergence.bend as Fix

# Within one pawn layout, pushes, promotions and captures already have fixed
# values. With all quiet replies indexed, every clock below 100 uses the same
# update. Once it reproduces its input, every remaining layer is identical.
def edges_clock(+h: Nat, +prev: T.Table, +xs: F.Edges, +acc: L.WDL, ok: {Fix.indexed(xs) == True{} : Bool}) ->
    {D.evaluate(h, prev, xs, acc) == D.evaluate(0n, prev, xs, acc) : L.WDL}:
  Fix.indexed_values(~D.fallback, ~D.fallback, 0n, h, 0n, 0n, prev, xs, acc, ok)

def at_clock(+h: Nat, +prev: T.Table, +g: G.Graph, +below: {Nat.is_lt(h, 100n) == True{} : Bool}, +ok: {Fix.closed(g) == True{} : Bool}) ->
    {S.sweep(h, prev, g) == S.sweep(0n, prev, g) : T.Table}:
  match g:
    case G.Outside{}: {==}
    case G.Vertex{True{}, _, +xs}:
      Equal.cong(L.WDL, T.Table, v => T.Uniform{v}, D.evaluate(h, prev, xs, L.Loss{}), D.evaluate(0n, prev, xs, L.Loss{}), edges_clock(h, prev, xs, L.Loss{}, ok))
    case G.Vertex{False{}, +mate, _}:
      %Equal.sym(Bool, Nat.is_lt(h, 100n), True{}, below) : {T.Uniform{ThreeV.terminal_value(_, mate)} == T.Uniform{ThreeV.terminal_value(True{}, mate)} : T.Table}
      {==}
    case G.Partition{+a, +b}:
      %at_clock(h, prev, a, below, K.and_left(Fix.closed(a), Fix.closed(b), ok)) : {S.sweep(h, prev, g) == T.join(_, S.sweep(0n, prev, b)) : T.Table}
      Equal.cong(T.Table, T.Table, t => T.join(S.sweep(h, prev, a), t), S.sweep(h, prev, b), S.sweep(0n, prev, b),
        at_clock(h, prev, b, below, K.and_right(Fix.closed(a), Fix.closed(b), ok)))

def exact(+n: Nat, +h: Nat, +g: G.Graph, +ok: {Fix.closed(g) == True{} : Bool}, +fits: {S.horizon(n, h) == True{} : Bool}) ->
    {Fix.table(Fix.run(~+graph => v => S.sweep(0n, v, graph), g, n)) == S.layers(n, h, g) : T.Table}:
  match n:
    case 0n: {==}
    case 1n++d:
      +i = Fix.run(~+graph => v => S.sweep(0n, v, graph), g, d)
      +p = S.layers(d, 1n+h, g)
      +below = Nat.is_lt(h, 100n)
      +tail = S.horizon(d, 1n+h)
      %Equal.sym(T.Table, Fix.table(Fix.advance(~+graph => v => S.sweep(0n, v, graph), g, i)), S.sweep(0n, Fix.table(i), g), Fix.advanced(~+graph => v => S.sweep(0n, v, graph), g, i, Fix.fixed(~+graph => v => S.sweep(0n, v, graph), g, d))) : {_ == S.sweep(h, p, g) : T.Table}
      %Equal.sym(T.Table, Fix.table(i), p, exact(d, 1n+h, g, ok, K.and_right(below, tail, fits))) : {S.sweep(0n, _, g) == S.sweep(h, p, g) : T.Table}
      Equal.sym(T.Table, S.sweep(h, p, g), S.sweep(0n, p, g), at_clock(h, p, g, K.and_left(below, tail, fits), ok))

def choose(ok: Bool, n: Nat, h: Nat, g: G.Graph) -> T.Table:
  match ok:
    case True{}: Fix.table(Fix.run(~+graph => v => S.sweep(0n, v, graph), g, n))
    case False{}: S.layers(n, h, g)

def layers(+n: Nat, +h: Nat, +g: G.Graph) -> T.Table:
  choose(Fix.closed(g) && S.horizon(n, h), n, h, g)

def chosen(+ok: Bool, +n: Nat, +h: Nat, +g: G.Graph, +eq: {Fix.closed(g) && S.horizon(n, h) == ok : Bool}) ->
    {choose(ok, n, h, g) == S.layers(n, h, g) : T.Table}:
  match ok:
    case False{}: {==}
    case True{}: exact(n, h, g, K.and_left(Fix.closed(g), S.horizon(n, h), eq), K.and_right(Fix.closed(g), S.horizon(n, h), eq))

def equivalent(+n: Nat, +h: Nat, +g: G.Graph) -> {layers(n, h, g) == S.layers(n, h, g) : T.Table}:
  chosen(Fix.closed(g) && S.horizon(n, h), n, h, g, {==})
