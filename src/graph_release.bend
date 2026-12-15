import Base
import ./four_man_graph.bend as D
import ./four_man_layers.bend as G

# After the last verification, consume the graph in parallel. Matching
# its known node types frees the packed edge lists without a sequential
# generic traversal of every field. The verdict is unchanged.
def edges(xs: D.Edges, v: Bool) -> Bool:
  match xs:
    case D.End{}: v
    case D.Fixed{_, t}: edges(t, v)
    case D.Other{_, _, t}: edges(t, v)
    case D.Wide{_, t}: edges(t, v)
    case D.Indexed{_, t}: edges(t, v)
    case D.TwoKeys{_, _, t}: edges(t, v)
    case D.ThreeKeys{_, _, _, t}: edges(t, v)
    case D.FourKeys{_, _, _, _, t}: edges(t, v)

def drain(g: G.Graph, v: Bool) -> Bool:
  match g:
    case G.Outside{}: v
    case G.Vertex{_, _, xs}: edges(xs, v)
    case G.Partition{l, r}: drain(r, drain(l, v))

def batch(n: Nat, g: G.Graph, v: Bool) -> Bool:
  match n g:
    case 0n _: drain(g, v)
    case 1n++d G.Partition{l, r}:
      a b = batch(d, l, True{}) batch(d, r, v)
      a && b
    case _ _: drain(g, v)

def consumed(+xs: D.Edges, +v: Bool) -> {edges(xs, v) == v : Bool}:
  match xs:
    case D.End{}: {==}
    case D.Fixed{_, +t}: consumed(t, v)
    case D.Other{_, _, +t}: consumed(t, v)
    case D.Wide{_, +t}: consumed(t, v)
    case D.Indexed{_, +t}: consumed(t, v)
    case D.TwoKeys{_, _, +t}: consumed(t, v)
    case D.ThreeKeys{_, _, _, +t}: consumed(t, v)
    case D.FourKeys{_, _, _, _, +t}: consumed(t, v)

def drained(+g: G.Graph, +v: Bool) -> {drain(g, v) == v : Bool}:
  match g:
    case G.Outside{}: {==}
    case G.Vertex{_, _, +xs}: consumed(xs, v)
    case G.Partition{+l, +r}:
      %Equal.sym(Bool, drain(l, v), v, drained(l, v)) : {drain(r, _) == v : Bool}
      drained(r, v)

def unchanged(+n: Nat, +g: G.Graph, +v: Bool) -> {batch(n, g, v) == v : Bool}:
  match n g:
    case 0n _: drained(g, v)
    case 1n++d G.Partition{+l, +r}:
      %Equal.sym(Bool, batch(d, l, True{}), True{}, unchanged(d, l, True{})) : {_ && batch(d, r, v) == v : Bool}
      unchanged(d, r, v)
    case 1n+_ G.Outside{}: {==}
    case 1n+_ G.Vertex{_, _, +xs}: consumed(xs, v)
