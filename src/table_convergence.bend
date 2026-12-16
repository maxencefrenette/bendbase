import Base
import ../laws/move_rules.bend as C
import ../laws/laws.bend as L
import ./four_man_graph.bend as F
import ./four_man_layers.bend as G
import ./wdl_trie.bend as T
import ./king_safety.bend as K
import ./kvk_move.bend as Move
import ./three_man_index.bend as I

def indexed(xs: F.Edges) -> Bool:
  match xs:
    case F.End{}: True{}
    case F.Other{_, _, _}: False{}
    case F.Fixed{_, t}: indexed(t)
    case F.Wide{_, t}: indexed(t)
    case F.Indexed{_, t}: indexed(t)
    case F.TwoKeys{_, _, t}: indexed(t)
    case F.ThreeKeys{_, _, _, t}: indexed(t)
    case F.FourKeys{_, _, _, _, t}: indexed(t)

def closed(g: G.Graph) -> Bool:
  match g:
    case G.Outside{}: True{}
    case G.Vertex{_, _, xs}: indexed(xs)
    case G.Partition{a, b}: closed(a) && closed(b)

# Indexed and fixed edges have no dependency on the clock or fallback.
def indexed_values(~left: @+f:Nat -> @+p:C.Position -> L.WDL, ~right: @+f:Nat -> @+p:C.Position -> L.WDL,
    +f: Nat, +h: Nat, +n: Nat, +j: Nat, +prev: T.Table, +xs: F.Edges, +acc: L.WDL, ok: {indexed(xs) == True{} : Bool}) ->
    {F.evaluate_with(~left, f, h, prev, xs, acc) == F.evaluate_with(~right, n, j, prev, xs, acc) : L.WDL}:
  match xs:
    case F.End{}: {==}
    case F.Other{_, _, _}: Empty.absurd({F.evaluate_with(~left, f, h, prev, xs, acc) == F.evaluate_with(~right, n, j, prev, xs, acc) : L.WDL}, Move.absurd_bool(ok))
    case F.Fixed{+v, +t}: indexed_values(~left, ~right, f, h, n, j, prev, t, L.better(acc, L.flip(v)), ok)
    case F.Wide{+a, +t}: indexed_values(~left, ~right, f, h, n, j, prev, t, F.improve(prev, a, acc), ok)
    case F.Indexed{+a, +t}: indexed_values(~left, ~right, f, h, n, j, prev, t, F.small_score(prev, a, acc), ok)
    case F.TwoKeys{+a, +b, +t}: indexed_values(~left, ~right, f, h, n, j, prev, t, F.small_score(prev, b, F.small_score(prev, a, acc)), ok)
    case F.ThreeKeys{+a, +b, +c, +t}: indexed_values(~left, ~right, f, h, n, j, prev, t, F.small_score(prev, c, F.small_score(prev, b, F.small_score(prev, a, acc))), ok)
    case F.FourKeys{+a, +b, +c, +d, +t}: indexed_values(~left, ~right, f, h, n, j, prev, t, F.small_score(prev, d, F.small_score(prev, c, F.small_score(prev, b, F.small_score(prev, a, acc)))), ok)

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
    case T.Uniform{_} T.Packed{_, _}: Empty.absurd({a == b : T.Table}, Move.absurd_bool(ok))
    case T.Fork{_, _} T.Packed{_, _}: Empty.absurd({a == b : T.Table}, Move.absurd_bool(ok))
    case T.Packed{_, _} _: Empty.absurd({a == b : T.Table}, Move.absurd_bool(ok))
    case T.Uniform{_} T.Quad{_, _, _, _}: Empty.absurd({a == b : T.Table}, Move.absurd_bool(ok))
    case T.Uniform{_} T.Slab{_,_,_,_,_}: Empty.absurd({a == b : T.Table}, Move.absurd_bool(ok))
    case T.Fork{_, _} T.Quad{_, _, _, _}: Empty.absurd({a == b : T.Table}, Move.absurd_bool(ok))
    case T.Fork{_, _} T.Slab{_,_,_,_,_}: Empty.absurd({a == b : T.Table}, Move.absurd_bool(ok))
    case T.Quad{_, _, _, _} _: Empty.absurd({a == b : T.Table}, Move.absurd_bool(ok))
    case T.Slab{_,_,_,_,_} _: Empty.absurd({a == b : T.Table}, Move.absurd_bool(ok))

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

def advance(~next: @+graph:G.Graph -> T.Table -> T.Table, +g: G.Graph, i: Iteration) -> Iteration:
  match i:
    case Finished{t}: Finished{t}
    case Running{+prev}:
      +t = next(g, prev)
      step(same(prev, t), t)

def run(~next: @+graph:G.Graph -> T.Table -> T.Table, +g: G.Graph, n: Nat) -> Iteration:
  match n:
    case 0n: Running{T.Uniform{L.Draw{}}}
    case 1n+d: advance(~next, g, run(~next, g, d))

def Fixed(~next: @+graph:G.Graph -> T.Table -> T.Table, +g: G.Graph, i: Iteration) -> Data:
  match i:
    case Running{_}: Unit
    case Finished{+t}: {next(g, t) == t : T.Table}

def step_fixed(~next: @+graph:G.Graph -> T.Table -> T.Table, +g: G.Graph, +eq: Bool, +p: T.Table, ok: {same(p, next(g, p)) == eq : Bool}) -> Fixed(~next, g, step(eq, next(g, p))):
  match eq:
    case False{}: Unit{}
    case True{}:
      +result = next(g, p)
      %same_exact(p, result, ok) : {next(g, _) == result : T.Table}
      {==}

def advancing(~next: @+graph:G.Graph -> T.Table -> T.Table, +g: G.Graph, +i: Iteration, fixed: Fixed(~next, g, i)) -> Fixed(~next, g, advance(~next, g, i)):
  match i:
    case Finished{t}: fixed
    case Running{+p}: step_fixed(~next, g, same(p, next(g, p)), p, {==})

def fixed(~next: @+graph:G.Graph -> T.Table -> T.Table, +g: G.Graph, +n: Nat) -> Fixed(~next, g, run(~next, g, n)):
  match n:
    case 0n: Unit{}
    case 1n++d: advancing(~next, g, run(~next, g, d), fixed(~next, g, d))

def step_table(+eq: Bool, +t: T.Table) -> {table(step(eq, t)) == t : T.Table}:
  match eq:
    case False{}: {==}
    case True{}: {==}

def advanced(~next: @+graph:G.Graph -> T.Table -> T.Table, +g: G.Graph, +i: Iteration, ok: Fixed(~next, g, i)) -> {table(advance(~next, g, i)) == next(g, table(i)) : T.Table}:
  match i:
    case Finished{+t}: Equal.sym(T.Table, next(g, t), t, ok)
    case Running{+p}: step_table(same(p, next(g, p)), next(g, p))
