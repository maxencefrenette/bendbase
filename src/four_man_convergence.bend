import Base
import ../laws/laws.bend as L
import ./four_man_layers.bend as G
import ./four_man_graph.bend as D
import ./four_man_material.bend as M
import ./four_man_value.bend as F
import ./capture_tables.bend as Lower
import ./three_man_value.bend as V
import ./king_safety.bend as K
import ./table_address.bend as Addr
import ./table_convergence.bend as Fix
import ./wdl_trie.bend as T

def step(+g: G.Graph, t: T.Table) -> T.Table: G.sweep(1n, 0n, t, g)

def same_step(+n: Nat, +h: Nat, +t: T.Table, +g: G.Graph, +ok: {Fix.closed(g) == True{} : Bool},
    +below: {Nat.is_lt(h, 100n) == True{} : Bool}) ->
    {G.sweep(1n+n, h, t, g) == step(g, t) : T.Table}:
  match g:
    case G.Outside{}: {==}
    case G.Vertex{True{}, _, +xs}:
      Equal.cong(L.WDL, T.Table, v => T.Uniform{v}, D.evaluate(n, h, t, xs, L.Loss{}), D.evaluate(0n, 0n, t, xs, L.Loss{}),
        Fix.indexed_values(~F.layer, ~F.layer, n, h, 0n, 0n, t, xs, L.Loss{}, ok))
    case G.Vertex{False{}, +mate, _}:
      %Equal.sym(Bool, Nat.is_lt(h, 100n), True{}, below) :
        {T.Uniform{V.terminal_value(_, mate)} == T.Uniform{V.terminal_value(True{}, mate)} : T.Table}
      {==}
    case G.Partition{+a, +b}:
      %same_step(n, h, t, a, K.and_left(Fix.closed(a), Fix.closed(b), ok), below) :
        {G.sweep(1n+n, h, t, g) == T.join(_, step(b, t)) : T.Table}
      Equal.cong(T.Table, T.Table, v => T.join(G.sweep(1n+n, h, t, a), v), G.sweep(1n+n, h, t, b), step(b, t),
        same_step(n, h, t, b, K.and_right(Fix.closed(a), Fix.closed(b), ok), below))

def boundary(+h: Nat, +g: G.Graph, +at_limit: {Nat.is_lt(h, 100n) == False{} : Bool}) ->
    {G.layers(0n, h, g) == T.Uniform{L.Draw{}} : T.Table}:
  match g:
    case G.Outside{}: {==}
    case G.Vertex{_, +mate, _}:
      %Equal.sym(Bool, Nat.is_lt(h, 100n), False{}, at_limit) :
        {T.Uniform{V.terminal_value(_, mate)} == T.Uniform{L.Draw{}} : T.Table}
      {==}
    case G.Partition{+a, +b}:
      %Equal.sym(T.Table, G.layers(0n, h, a), T.Uniform{L.Draw{}}, boundary(h, a, at_limit)) :
        {T.join(_, G.layers(0n, h, b)) == T.Uniform{L.Draw{}} : T.Table}
      %Equal.sym(T.Table, G.layers(0n, h, b), T.Uniform{L.Draw{}}, boundary(h, b, at_limit)) :
        {T.join(T.Uniform{L.Draw{}}, _) == T.Uniform{L.Draw{}} : T.Table}
      {==}

def horizon(n: Nat, +h: Nat) -> Bool:
  match n:
    case 0n: Bool.not(Nat.is_lt(h, 100n))
    case 1n+j: Nat.is_lt(h, 100n) && horizon(j, 1n+h)

def exact(+n: Nat, +h: Nat, +g: G.Graph, +ok: {Fix.closed(g) == True{} : Bool}, +fits: {horizon(n, h) == True{} : Bool}) ->
    {Fix.table(Fix.run(~step, g, n)) == G.layers(n, h, g) : T.Table}:
  match n:
    case 0n: Equal.sym(T.Table, G.layers(0n, h, g), T.Uniform{L.Draw{}}, boundary(h, g, G.not_true(Nat.is_lt(h, 100n), fits)))
    case 1n++j:
      +i = Fix.run(~step, g, j)
      +p = G.layers(j, 1n+h, g)
      +below = Nat.is_lt(h, 100n)
      +tail = horizon(j, 1n+h)
      %Equal.sym(T.Table, Fix.table(Fix.advance(~step, g, i)), step(g, Fix.table(i)), Fix.advanced(~step, g, i, Fix.fixed(~step, g, j))) :
        {_ == G.sweep(1n+j, h, p, g) : T.Table}
      %Equal.sym(T.Table, Fix.table(i), p, exact(j, 1n+h, g, ok, K.and_right(below, tail, fits))) :
        {step(g, _) == G.sweep(1n+j, h, p, g) : T.Table}
      Equal.sym(T.Table, G.sweep(1n+j, h, p, g), step(g, p), same_step(j, h, p, g, ok, K.and_left(below, tail, fits)))

def choose(closed: Bool, n: Nat, g: G.Graph) -> T.Table:
  match closed:
    case True{}: Fix.table(Fix.run(~step, g, n))
    case False{}: G.layers(n, 0n, g)

def chosen(+closed: Bool, +g: G.Graph, +eq: {Fix.closed(g) == closed : Bool}) ->
    {choose(closed, 100n, g) == G.layers(100n, 0n, g) : T.Table}:
  match closed:
    case False{}: {==}
    case True{}: exact(100n, 0n, g, eq, {==})

def generate(+width: Nat, +pair: M.Pairing, +owner: Bool, cache: Lower.Cache) -> T.Table:
  +g = G.graph(width, Addr.one(), Addr.zero(), D.Layout{pair, owner, width}, cache)
  choose(Fix.closed(g), 100n, g)

def generated(+width: Nat, +pair: M.Pairing, +owner: Bool, +cache: Lower.Cache, good: Lower.Good(cache)) ->
    D.Valid(D.Layout{pair, owner, width}, 100n, 0n, generate(width, pair, owner, cache)):
  +s = {D.Layout{pair, owner, width} : D.Layout}
  +g = G.graph(width, Addr.one(), Addr.zero(), s, cache)
  %Equal.sym(T.Table, choose(Fix.closed(g), 100n, g), G.layers(100n, 0n, g), chosen(Fix.closed(g), g, {==})) : D.Valid(s, 100n, 0n, _)
  G.iterated(100n, 0n, width, pair, owner, cache, good)
