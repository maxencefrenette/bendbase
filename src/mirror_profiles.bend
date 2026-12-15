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

def block(ok: Bool, n: Nat, bit: A.Key, k: A.Key, s: D.Layout, first: D.Layout, cache: Lower.Cache, all: Q.Ranks, t: Q.Ranks) -> Bool:
  match ok:
    case True{}: True{}
    case False{}: Sym.verify(Sym.Reflected{first}, n, bit, k, s, cache, all, t)

def common(+n: Nat, +bit: A.Key, +k: A.Key, +p: M.Pairing, +w: Nat,
    +yes: {Atlas.block(True{}, I.ordered_pair(p), w, n, bit, k) == True{} : Bool}) ->
    {aligned(n, bit, k, Geo.away(p, w, True{}), Geo.home(p, w)) == True{} : Bool}:
  match n:
    case 0n: Geo.eligible(2, True{}, p, w, k, k, yes)
    case 1n++d:
      +next = A.double(bit)
      +j = A.combine(k, bit)
      +s = Geo.away(p, w, True{})
      +t = Geo.home(p, w)
      +a = Atlas.block(True{}, I.ordered_pair(p), w, d, next, k)
      +b = Atlas.block(True{}, I.ordered_pair(p), w, d, next, j)
      Range.holds(aligned(d, next, k, s, t), aligned(d, next, j, s, t),
        common(d, next, k, p, w, K.and_left(a, b, yes)), common(d, next, j, p, w, K.and_right(a, b, yes)))

def shortcut(enabled: Bool, known: Bool, n: Nat, bit: A.Key, k: A.Key, s: D.Layout, first: D.Layout) -> Bool:
  match enabled known:
    case True{} True{}: True{}
    case _ _: aligned(n, bit, k, s, first)

def accelerated(+e: Bool, +known: Bool, +n: Nat, +bit: A.Key, +k: A.Key, +p: M.Pairing, +w: Nat,
    valid: Atlas.Valid(e, Atlas.check(known, True{}, I.ordered_pair(p), w, n, bit, k))) ->
    {aligned(n, bit, k, Geo.away(p, w, True{}), Geo.home(p, w)) ==
      shortcut(e, known, n, bit, k, Geo.away(p, w, True{}), Geo.home(p, w)) : Bool}:
  match e known:
    case True{} True{}: common(n, bit, k, p, w, valid)
    case True{} False{}: {==}
    case False{} _: {==}

def check(+e: Bool, prefix: Nat, +n: Nat, +bit: A.Key, +k: A.Key, +s: D.Layout, +first: D.Layout, +cache: Lower.Cache, +all: Q.Ranks, +t: Q.Ranks) -> Bool:
  match prefix n:
    case 0n _: block(shortcut(e, Atlas.applies(True{}, n, k), n, bit, k, s, first), n, bit, k, s, first, cache, all, t)
    case 1n+_ 0n: Sym.check(Sym.Reflected{first}, s, cache, k, all, t)
    case 1n++i 1n++d:
      +next = A.double(bit)
      l r = check(e, i, d, next, k, s, first, cache, all, Q.child(False{}, t)) check(e, i, d, next, A.combine(k, bit), s, first, cache, all, Q.child(True{}, t))
      l && r

def accepted(+ok: Bool, +n: Nat, +bit: A.Key, +k: A.Key, +s: D.Layout, +first: D.Layout, +cache: Lower.Cache, +all: Q.Ranks, +t: Q.Ranks,
             eq: {aligned(n, bit, k, s, first) == ok : Bool}, yes: {block(ok, n, bit, k, s, first, cache, all, t) == True{} : Bool}) ->
    {Sym.verify(Sym.Reflected{first}, n, bit, k, s, cache, all, t) == True{} : Bool}:
  match ok:
    case True{}: verified(n, bit, k, s, first, cache, all, t, eq)
    case False{}: yes

def sound(+e: Bool, +prefix: Nat, +n: Nat, +bit: A.Key, +k: A.Key, +pair: M.Pairing, +w: Nat, +cache: Lower.Cache, +all: Q.Ranks, +t: Q.Ranks,
          +valid: Atlas.Valid(e, Atlas.verify(True{}, I.ordered_pair(pair), w, prefix, n, bit, k)),
          +yes: {check(e, prefix, n, bit, k, Geo.away(pair, w, True{}), Geo.home(pair, w), cache, all, t) == True{} : Bool}) ->
    {Sym.verify(Sym.Reflected{Geo.home(pair, w)}, n, bit, k, Geo.away(pair, w, True{}), cache, all, t) == True{} : Bool}:
  match prefix n:
    case 0n _:
      +s = Geo.away(pair, w, True{})
      +first = Geo.home(pair, w)
      +on = Atlas.applies(True{}, n, k)
      accepted(shortcut(e, on, n, bit, k, s, first), n, bit, k, s, first, cache, all, t, accelerated(e, on, n, bit, k, pair, w, valid), yes)
    case 1n+_ 0n: yes
    case 1n++i 1n++d:
      +next = A.double(bit)
      +j = A.combine(k, bit)
      +s = Geo.away(pair, w, True{})
      +first = Geo.home(pair, w)
      +l = Q.child(False{}, t)
      +r = Q.child(True{}, t)
      +p = {Sym.Reflected{first} : Sym.Plan}
      +a = check(e, i, d, next, k, s, first, cache, all, l)
      +b = check(e, i, d, next, j, s, first, cache, all, r)
      +x = Atlas.verify(True{}, I.ordered_pair(pair), w, i, d, next, k)
      +y = Atlas.verify(True{}, I.ordered_pair(pair), w, i, d, next, j)
      Range.holds(Sym.verify(p, d, next, k, s, cache, all, l), Sym.verify(p, d, next, j, s, cache, all, r),
        sound(e, i, d, next, k, pair, w, cache, all, l, Atlas.left(e, x, y, valid), K.and_left(a, b, yes)),
        sound(e, i, d, next, j, pair, w, cache, all, r, Atlas.right(e, x, y, valid), K.and_right(a, b, yes)))

def run(e: Bool, +w: Nat, +p: M.Pairing, cache: Lower.Cache, +t: Q.Ranks) -> Bool:
  check(e, 13n, w, A.one(), A.zero(), D.Layout{p, False{}, w}, D.Layout{p, True{}, w}, cache, t, t)

def exact(+e: Bool, +w: Nat, +p: M.Pairing, +cache: Lower.Cache, +t: Q.Ranks, valid: Atlas.Valid(e, Atlas.group(True{}, I.ordered_pair(p), w)),
          yes: {run(e, w, p, cache, t) == True{} : Bool}) ->
    {Sym.reflected(w, p, cache, t) == True{} : Bool}:
  sound(e, 13n, w, A.one(), A.zero(), p, w, cache, t, t, valid, yes)
