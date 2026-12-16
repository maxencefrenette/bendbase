import Base
import ./kvk_move.bend as Move
import ./square_range.bend as Range
import ./wave_view.bend as V
import ./four_man_layers.bend as G
import ./graph_profiles.bend as Q
import ./clock_profile.bend as P

# The erased profile tree follows exactly the partition of the move graph.
def interior(g: G.Graph) -> Bool:
  match g:
    case G.Vertex{_, _, _}: False{}
    case _: True{}

def reference(+all: Q.Ranks, g: G.Graph, +t: Q.Ranks) -> Bool:
  match g:
    case G.Partition{l, r}:
      a b = reference(all, l, Q.child(False{}, t)) reference(all, r, Q.child(True{}, t))
      a && b
    case leaf: Q.check(all, leaf, t)

def empty(+all: Q.Ranks, +t: Q.Ranks, yes: {reference(all, G.Outside{}, t) == True{} : Bool}) ->
    {t == Q.Rank{P.Drawn{}} : Q.Ranks}:
  match t:
    case Q.Rank{P.Drawn{}}: {==}
    case Q.Rank{P.WinIn{_}}: Empty.absurd({t == Q.Rank{P.Drawn{}} : Q.Ranks}, Move.absurd_bool(yes))
    case Q.Rank{P.LossIn{_}}: Empty.absurd({t == Q.Rank{P.Drawn{}} : Q.Ranks}, Move.absurd_bool(yes))
    case Q.Branch{_, _}: Empty.absurd({t == Q.Rank{P.Drawn{}} : Q.Ranks}, Move.absurd_bool(yes))
    case Q.Quad{_, _, _, _}: Empty.absurd({t == Q.Rank{P.Drawn{}} : Q.Ranks}, Move.absurd_bool(yes))

def parent(+all: Q.Ranks, +g: G.Graph, +x: Q.Ranks, +y: Q.Ranks,
           valid: {interior(g) == True{} : Bool},
           left: {reference(all, G.subtree(False{}, g), x) == True{} : Bool}, right: {reference(all, G.subtree(True{}, g), y) == True{} : Bool}) ->
    {reference(all, g, Q.join(x, y)) == True{} : Bool}:
  match g:
    case G.Outside{}:
      +d = {Q.Rank{P.Drawn{}} : Q.Ranks}
      %Equal.sym(Q.Ranks, x, d, empty(all, x, left)) : {reference(all, g, Q.join(_, y)) == True{} : Bool}
      %Equal.sym(Q.Ranks, y, d, empty(all, y, right)) : {reference(all, g, Q.join(d, _)) == True{} : Bool}
      {==}
    case G.Vertex{_, _, _}: Empty.absurd({reference(all, g, Q.join(x, y)) == True{} : Bool}, Move.absurd_bool(valid))
    case G.Partition{+l, +r}:
      +t = Q.join(x, y)
      %Equal.sym(Q.Ranks, Q.child(False{}, t), x, V.joined(False{}, x, y)) :
        {reference(all, l, _) && reference(all, r, Q.child(True{}, t)) == True{} : Bool}
      %Equal.sym(Q.Ranks, Q.child(True{}, t), y, V.joined(True{}, x, y)) :
        {reference(all, l, x) && reference(all, r, _) == True{} : Bool}
      Range.holds(reference(all, l, x), reference(all, r, y), left, right)

def terminal(+all: Q.Ranks, +g: G.Graph, +p: P.Profile, ok: {Q.check(all, g, Q.Rank{p}) == True{} : Bool}) ->
    {reference(all, g, Q.Rank{p}) == True{} : Bool}:
  match g:
    case G.Outside{}: ok
    case G.Vertex{_, _, _}: ok
    case G.Partition{_, _}: Empty.absurd({reference(all, g, Q.Rank{p}) == True{} : Bool}, Move.absurd_bool(ok))
