import Base
import ../laws/laws.bend as L
import ./four_man_graph.bend as D
import ./four_man_layers.bend as G
import ./four_man_index.bend as I
import ./retrograde_masks.bend as Mask

# Most winning zeroing moves arrive as a single edge. If one appears
# later, stop immediately. The queue ignores reverse links to a parent
# that has already been settled.
def edges(~location: @+x:U32 -> U32, ~put: @+c:Bool -> @+s:Bool -> @+p:U32 -> U32 -> Mask.Work -> Mask.Work, +compact: Bool, +sorted: Bool, +k: U32, xs: D.Edges, +n: U32, w: Mask.Work) -> Mask.Work:
  match xs:
    case D.End{}: Mask.seed(~location, k, n, w)
    case D.Fixed{L.Loss{}, _}: Mask.label(~location, k, 1, w)
    case D.Fixed{L.Win{}, t}: edges(~location, ~put, compact, sorted, k, t, n, w)
    case D.Fixed{L.Draw{}, t}: edges(~location, ~put, compact, sorted, k, t, U32.inc(n), w)
    case D.Other{_, _, t}: edges(~location, ~put, compact, sorted, k, t, U32.inc(n), w)
    case D.Wide{_, t}: edges(~location, ~put, compact, sorted, k, t, U32.inc(n), w)
    case D.Indexed{a, t}: edges(~location, ~put, compact, sorted, k, t, U32.inc(n), put(compact, sorted, k, a, w))
    case D.TwoKeys{a, b, t}: edges(~location, ~put, compact, sorted, k, t, U32.add(n, 2), put(compact, sorted, k, b, put(compact, sorted, k, a, w)))
    case D.ThreeKeys{a, b, c, t}: edges(~location, ~put, compact, sorted, k, t, U32.add(n, 3), put(compact, sorted, k, c, put(compact, sorted, k, b, put(compact, sorted, k, a, w))))
    case D.FourKeys{a, b, c, d, t}: edges(~location, ~put, compact, sorted, k, t, U32.add(n, 4), put(compact, sorted, k, d, put(compact, sorted, k, c, put(compact, sorted, k, b, put(compact, sorted, k, a, w)))))

def index_graph(~location: @+x:U32 -> U32, ~put: @+c:Bool -> @+s:Bool -> @+p:U32 -> U32 -> Mask.Work -> Mask.Work,
                g: G.Graph, +compact: Bool, +sorted: Bool, +k: U32, +stride: U32, w: Mask.Work) -> Mask.Work:
  match g:
    case G.Outside{}: w
    case G.Vertex{False{}, False{}, _}: w
    case G.Vertex{False{}, True{}, _}: Mask.label(~location, I.expand_slot(compact, k), 2, w)
    case G.Vertex{True{}, _, xs}: edges(~location, ~put, compact, sorted, I.expand_slot(compact, k), xs, 0, w)
    case G.Partition{l, r}:
      +next = U32.shl(stride)
      index_graph(~location, ~put, r, compact, sorted, U32.or(k, stride), next, index_graph(~location, ~put, l, compact, sorted, k, next, w))

# The first split in the graph fixes the turn. A quiet successor is
# always on the opposite side of that split, even after reflection.
def halves(~location: @+k:U32 -> U32, ~put: @+c:Bool -> @+s:Bool -> @+p:U32 -> U32 -> Mask.Work -> Mask.Work,
           g: G.Graph, +compact: Bool, +sorted: Bool, +bits: Nat, black: Mask.Fields, white: Mask.Fields) -> Mask.Work & Mask.Work:
  match g:
    case G.Partition{l, r}:
      a b = index_graph(~location, ~put, l, compact, sorted, 0, 2, Mask.allocate(black, bits)) index_graph(~location, ~put, r, compact, sorted, 1, 2, Mask.allocate(white, bits))
      (a, b)
    case _:
      a b = Mask.allocate(black, bits) Mask.allocate(white, bits)
      (a, b)
