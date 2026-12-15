import Base
import ./move_targets.bend as Targets
import ./pawn_layers.bend as Layers
import ./pawn_reflection.bend as R
import ./pawn_index.bend as I
import ./table_address.bend as A
import ./table_layout.bend as Plane
import ./pawn_cache.bend as B
import ./graph_profiles.bend as Q
import ./clock_profile.bend as Clock
import ./four_man_layers.bend as G
import ./four_man_material.bend as M

# A file reflection does not preserve castling. Rebuild the 4 x 64 x 2
# reserved addresses from the new physical placement. After at most two
# quiet moves the king or rook must have moved and the right has gone.
# The same equation checker covers these proposed replacement profiles.
def result(t: Q.Ranks, g: G.Graph) -> Q.Ranks:
  match g:
    case G.Vertex{live, mate, edges}: Q.Rank{Q.result(t, live, mate, edges)}
    case _: Q.Rank{Clock.Drawn{}}

# Descend only through the prefixes which could contain a reserved slot.
# Read quiet successors from the preceding sweep, but share all ordinary
# subtrees directly with the original table.
def replace(+moves: Targets.Table, n: Nat, untouched: Bool, +bit: A.Key, +k: A.Key, +w: Nat, +s: Plane.Layout, +cache: B.Stock, +before: Q.Ranks, +x: Q.Ranks) -> Q.Ranks:
  match n untouched:
    case _ True{}: x
    case 0n False{}: result(before, Layers.entry(moves, w, s, 64, cache, k))
    case 1n++j False{}:
      +next = A.double(bit)
      +other = A.combine(k, bit)
      l r = replace(moves, j, R.clear(next, k), next, k, w, s, cache, before, Q.child(False{}, x)) replace(moves, j, R.clear(next, other), next, other, w, s, cache, before, Q.child(True{}, x))
      Q.Branch{l, r}

def replaced(+moves: Targets.Table, +n: Nat, +untouched: Bool, +bit: A.Key, +k: A.Key, +w: Nat, +s: Plane.Layout, +cache: B.Stock, +before: Q.Ranks, +x: Q.Ranks) ->
    R.Related(n, untouched, bit, k, x, replace(moves, n, untouched, bit, k, w, s, cache, before, x)):
  match n untouched:
    case _ True{}: {==}
    case 0n False{}: Unit{}
    case 1n++j False{}:
      +next = A.double(bit)
      +other = A.combine(k, bit)
      (replaced(moves, j, R.clear(next, k), next, k, w, s, cache, before, Q.child(False{}, x)),
       replaced(moves, j, R.clear(next, other), next, other, w, s, cache, before, Q.child(True{}, x)))

def sweep(+moves: Targets.Table, +w: Nat, s: Plane.Layout, cache: B.Stock, before: Q.Ranks, t: Q.Ranks) -> Q.Ranks:
  replace(moves, w, False{}, A.one(), A.zero(), w, s, cache, before, t)

def patch(+moves: Targets.Table, c: Bool, +w: Nat, +s: I.Layout, +cache: B.Stock, +t: Q.Ranks) -> Q.Ranks:
  match c s:
    case True{} I.WithPiece{_, _, _, M.Rook{}}:
      +l = {Plane.Layout{True{}, Plane.FixedPawns{s}} : Plane.Layout}
      sweep(moves, w, l, cache, sweep(moves, w, l, cache, t, t), t)
    case _ _: t

def patched(+moves: Targets.Table, +w: Nat, +s: I.Layout, +cache: B.Stock, +t: Q.Ranks) ->
    R.Related(w, False{}, A.one(), A.zero(), t, patch(moves, True{}, w, s, cache, t)):
  match s:
    case I.WithPiece{_, _, _, M.Rook{}}:
      +l = {Plane.Layout{True{}, Plane.FixedPawns{s}} : Plane.Layout}
      replaced(moves, w, False{}, A.one(), A.zero(), w, l, cache, sweep(moves, w, l, cache, t, t), t)
    case I.WithPiece{_, _, _, M.Queen{}}: R.unchanged(w, False{}, A.one(), A.zero(), t)
    case I.WithPiece{_, _, _, M.Bishop{}}: R.unchanged(w, False{}, A.one(), A.zero(), t)
    case I.WithPiece{_, _, _, M.Knight{}}: R.unchanged(w, False{}, A.one(), A.zero(), t)
    case I.Solo{_, _}: R.unchanged(w, False{}, A.one(), A.zero(), t)
    case I.WithPawn{_, _, _, _}: R.unchanged(w, False{}, A.one(), A.zero(), t)
