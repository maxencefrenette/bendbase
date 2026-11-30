import Base
import ../laws/laws.bend as L
import ./pawn_layers.bend as S
import ./three_man_value.bend as ThreeV
import ./pawn_graph.bend as D
import ./four_man_graph.bend as F
import ./four_man_layers.bend as G
import ./wdl_trie.bend as T
import ./king_safety.bend as K
import ./kvk_move.bend as Move
import ./three_man_index.bend as I

# Within one pawn layout, pushes, promotions and captures already have fixed
# values. With all quiet replies indexed, every clock below 100 uses the same
# update. Once it reproduces its input, every remaining layer is identical.
def indexed(xs: F.Edges) -> Bool:
  match xs:
    case F.End{}: True{}
    case F.Other{_, _, _}: False{}
    case F.Fixed{_, t}: indexed(t)
    case F.Indexed{_, t}: indexed(t)
    case F.TwoKeys{_, _, t}: indexed(t)
    case F.ThreeKeys{_, _, _, t}: indexed(t)
    case F.FourKeys{_, _, _, _, t}: indexed(t)

def closed(g: G.Graph) -> Bool:
  match g:
    case G.Outside{}: True{}
    case G.Vertex{_, _, xs}: indexed(xs)
    case G.Partition{a, b}: closed(a) && closed(b)

def same(a: T.Table, b: T.Table) -> Bool:
  match a b:
    case T.Uniform{+v} T.Uniform{+w}: I.yes({v == w : L.WDL}, T.equal(v, w))
    case T.Fork{l, r} T.Fork{x, y}: same(l, x) && same(r, y)
    case _ _: False{}

def same_exact(+a: T.Table, +b: T.Table, +ok: {same(a, b) == True{} : Bool}) -> {a == b : T.Table}:
  match a b:
    case T.Uniform{+v} T.Uniform{+w}: Equal.cong(L.WDL, T.Table, x => T.Uniform{x}, v, w, I.witness({v == w : L.WDL}, T.equal(v, w), ok))
    case T.Fork{+l, +r} T.Fork{+x, +y}:
      %same_exact(l, x, K.and_left(same(l, x), same(r, y), ok)) : {T.Fork{l, r} == T.Fork{_, y} : T.Table}
      Equal.cong(T.Table, T.Table, t => T.Fork{l, t}, r, y, same_exact(r, y, K.and_right(same(l, x), same(r, y), ok)))
    case T.Uniform{_} T.Fork{_, _}: Empty.absurd({a == b : T.Table}, Move.absurd_bool(ok))
    case T.Fork{_, _} T.Uniform{_}: Empty.absurd({a == b : T.Table}, Move.absurd_bool(ok))

def edges_clock(+h: Nat, +prev: T.Table, +xs: F.Edges, +acc: L.WDL, ok: {indexed(xs) == True{} : Bool}) ->
    {D.evaluate(h, prev, xs, acc) == D.evaluate(0n, prev, xs, acc) : L.WDL}:
  match xs:
    case F.End{}: {==}
    case F.Other{_, _, _}: Empty.absurd({D.evaluate(h, prev, xs, acc) == D.evaluate(0n, prev, xs, acc) : L.WDL}, Move.absurd_bool(ok))
    case F.Fixed{+v, +t}: edges_clock(h, prev, t, L.better(acc, L.flip(v)), ok)
    case F.Indexed{+a, +t}: edges_clock(h, prev, t, F.improve(prev, a, acc), ok)
    case F.TwoKeys{+a, +b, +t}: edges_clock(h, prev, t, F.improve(prev, b, F.improve(prev, a, acc)), ok)
    case F.ThreeKeys{+a, +b, +c, +t}: edges_clock(h, prev, t, F.improve(prev, c, F.improve(prev, b, F.improve(prev, a, acc))), ok)
    case F.FourKeys{+a, +b, +c, +d, +t}: edges_clock(h, prev, t, F.improve(prev, d, F.improve(prev, c, F.improve(prev, b, F.improve(prev, a, acc)))), ok)

def at_clock(+h: Nat, +prev: T.Table, +g: G.Graph, +below: {Nat.is_lt(h, 100n) == True{} : Bool}, +ok: {closed(g) == True{} : Bool}) ->
    {S.sweep(h, prev, g) == S.sweep(0n, prev, g) : T.Table}:
  match g:
    case G.Outside{}: {==}
    case G.Vertex{True{}, _, +xs}:
      Equal.cong(L.WDL, T.Table, v => T.Uniform{v}, D.evaluate(h, prev, xs, L.Loss{}), D.evaluate(0n, prev, xs, L.Loss{}), edges_clock(h, prev, xs, L.Loss{}, ok))
    case G.Vertex{False{}, +mate, _}:
      %Equal.sym(Bool, Nat.is_lt(h, 100n), True{}, below) : {T.Uniform{ThreeV.terminal_value(_, mate)} == T.Uniform{ThreeV.terminal_value(True{}, mate)} : T.Table}
      {==}
    case G.Partition{+a, +b}:
      %at_clock(h, prev, a, below, K.and_left(closed(a), closed(b), ok)) : {S.sweep(h, prev, g) == T.join(_, S.sweep(0n, prev, b)) : T.Table}
      Equal.cong(T.Table, T.Table, t => T.join(S.sweep(h, prev, a), t), S.sweep(h, prev, b), S.sweep(0n, prev, b),
        at_clock(h, prev, b, below, K.and_right(closed(a), closed(b), ok)))

type Iteration is Data:
  Running{table: T.Table}
  Finished{table: T.Table}

def table(i: Iteration) -> T.Table:
  match i:
    case Running{t}: t
    case Finished{t}: t

def step(eq: Bool, t: T.Table) -> Iteration:
  match eq:
    case False{}: Running{t}
    case True{}: Finished{t}

def advance(+g: G.Graph, i: Iteration) -> Iteration:
  match i:
    case Finished{t}: Finished{t}
    case Running{+prev}:
      +t = S.sweep(0n, prev, g)
      step(same(prev, t), t)

def run(n: Nat, +g: G.Graph) -> Iteration:
  match n:
    case 0n: Running{T.Uniform{L.Draw{}}}
    case 1n+d: advance(g, run(d, g))

def Fixed(+g: G.Graph, i: Iteration) -> Data:
  match i:
    case Running{_}: Unit
    case Finished{+t}: {S.sweep(0n, t, g) == t : T.Table}

def step_fixed(+eq: Bool, +g: G.Graph, +p: T.Table, ok: {same(p, S.sweep(0n, p, g)) == eq : Bool}) -> Fixed(g, step(eq, S.sweep(0n, p, g))):
  match eq:
    case False{}: Unit{}
    case True{}:
      +next = S.sweep(0n, p, g)
      %same_exact(p, next, ok) : {S.sweep(0n, _, g) == next : T.Table}
      {==}

def advancing(+g: G.Graph, +i: Iteration, fixed: Fixed(g, i)) -> Fixed(g, advance(g, i)):
  match i:
    case Finished{t}: fixed
    case Running{+p}: step_fixed(same(p, S.sweep(0n, p, g)), g, p, {==})

def fixed(+n: Nat, +g: G.Graph) -> Fixed(g, run(n, g)):
  match n:
    case 0n: Unit{}
    case 1n++d: advancing(g, run(d, g), fixed(d, g))

def step_table(+eq: Bool, +t: T.Table) -> {table(step(eq, t)) == t : T.Table}:
  match eq:
    case False{}: {==}
    case True{}: {==}

def advanced(+g: G.Graph, +i: Iteration, ok: Fixed(g, i)) -> {table(advance(g, i)) == S.sweep(0n, table(i), g) : T.Table}:
  match i:
    case Finished{+t}: Equal.sym(T.Table, S.sweep(0n, t, g), t, ok)
    case Running{+p}: step_table(same(p, S.sweep(0n, p, g)), S.sweep(0n, p, g))

def exact(+n: Nat, +h: Nat, +g: G.Graph, +ok: {closed(g) == True{} : Bool}, +fits: {S.horizon(n, h) == True{} : Bool}) ->
    {table(run(n, g)) == S.layers(n, h, g) : T.Table}:
  match n:
    case 0n: {==}
    case 1n++d:
      +i = run(d, g)
      +p = S.layers(d, 1n+h, g)
      +below = Nat.is_lt(h, 100n)
      +tail = S.horizon(d, 1n+h)
      %Equal.sym(T.Table, table(advance(g, i)), S.sweep(0n, table(i), g), advanced(g, i, fixed(d, g))) : {_ == S.sweep(h, p, g) : T.Table}
      %Equal.sym(T.Table, table(i), p, exact(d, 1n+h, g, ok, K.and_right(below, tail, fits))) : {S.sweep(0n, _, g) == S.sweep(h, p, g) : T.Table}
      Equal.sym(T.Table, S.sweep(h, p, g), S.sweep(0n, p, g), at_clock(h, p, g, K.and_left(below, tail, fits), ok))

def choose(ok: Bool, n: Nat, h: Nat, g: G.Graph) -> T.Table:
  match ok:
    case True{}: table(run(n, g))
    case False{}: S.layers(n, h, g)

def layers(+n: Nat, +h: Nat, +g: G.Graph) -> T.Table:
  choose(closed(g) && S.horizon(n, h), n, h, g)

def chosen(+ok: Bool, +n: Nat, +h: Nat, +g: G.Graph, +eq: {closed(g) && S.horizon(n, h) == ok : Bool}) ->
    {choose(ok, n, h, g) == S.layers(n, h, g) : T.Table}:
  match ok:
    case False{}: {==}
    case True{}: exact(n, h, g, K.and_left(closed(g), S.horizon(n, h), eq), K.and_right(closed(g), S.horizon(n, h), eq))

def equivalent(+n: Nat, +h: Nat, +g: G.Graph) -> {layers(n, h, g) == S.layers(n, h, g) : T.Table}:
  chosen(closed(g) && S.horizon(n, h), n, h, g, {==})
