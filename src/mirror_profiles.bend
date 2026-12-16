import Base
import ./officer_atlas.bend as Atlas
import ./officer_geometry.bend as Geo
import ./four_man_index.bend as I
import ./table_address.bend as A
import ./four_man_graph.bend as D
import ./four_man_material.bend as M
import ./four_man_symmetry.bend as Match
import ./graph_profiles.bend as Q
import ./symmetric_profiles.bend as Sym
import ./capture_tables.bend as Lower
import ./king_safety.bend as K
import ./square_range.bend as Range

# The low 13 bits fix the turn and both king squares, including the
# tags used for castling. Most blocks then need only a numeric check
# of the reflection. A failed block still runs the full verifier.
def aligned(n: Nat, +bit: A.Key, +k: A.Key, +s: D.Layout, +first: D.Layout) -> Bool:
  match n:
    case 0n: Match.eligible(2, True{}, s, first, k, k)
    case 1n++d:
      +next = A.double(bit)
      l r = aligned(d, next, k, s, first) aligned(d, next, A.combine(k, bit), s, first)
      l && r

def verified(+n: Nat, +bit: A.Key, +k: A.Key, +s: D.Layout, +first: D.Layout, +cache: Lower.Cache, +all: Q.Ranks, +t: Q.Ranks,
             +yes: {aligned(n, bit, k, s, first) == True{} : Bool}) ->
    {Sym.verify(Sym.Reflected{first}, n, bit, k, s, cache, all, t) == True{} : Bool}:
  match n:
    case 0n:
      %Equal.sym(Bool, Match.eligible(2, True{}, s, first, k, k), True{}, yes) :
        {Sym.mirror(_, s, cache, k, all, t) == True{} : Bool}
      {==}
    case 1n++d:
      +next = A.double(bit)
      +j = A.combine(k, bit)
      +l = Q.child(False{}, t)
      +r = Q.child(True{}, t)
      +p = {Sym.Reflected{first} : Sym.Plan}
      +a = aligned(d, next, k, s, first)
      +b = aligned(d, next, j, s, first)
      Range.holds(Sym.verify(p, d, next, k, s, cache, all, l), Sym.verify(p, d, next, j, s, cache, all, r),
        verified(d, next, k, s, first, cache, all, l, K.and_left(a, b, yes)),
        verified(d, next, j, s, first, cache, all, r, K.and_right(a, b, yes)))

def common(+n: Nat, +bit: A.Key, +k: A.Key, +p: M.Pairing, +w: Nat,
    +yes: {Atlas.block(True{}, I.ordered_pair(p), w, n, bit, k) == True{} : Bool}) ->
    {aligned(n, bit, k, Geo.away(p, w, True{}), Geo.home(p, w)) == True{} : Bool}:
  match n:
    case 0n: Geo.eligible(2, True{}, p, w, k, k, Atlas.leaf(True{},I.ordered_pair(p),w,bit,k,yes))
    case 1n++d:
      +next = A.double(bit)
      +j = A.combine(k, bit)
      +s = Geo.away(p, w, True{})
      +t = Geo.home(p, w)
      +a = Atlas.block(True{}, I.ordered_pair(p), w, d, next, k)
      +b = Atlas.block(True{}, I.ordered_pair(p), w, d, next, j)
      +both = Atlas.split(True{},I.ordered_pair(p),w,d,bit,k,yes)
      Range.holds(aligned(d, next, k, s, t), aligned(d, next, j, s, t),
        common(d, next, k, p, w, K.and_left(a, b, both)), common(d, next, j, p, w, K.and_right(a, b, both)))
