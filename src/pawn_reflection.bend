import Base
import ./four_man_graph.bend as D
import ./pawn_value.bend as Value
import ../laws/laws.bend as L
import ./table_address.bend as A
import ./table_layout.bend as I
import ./pawn_index.bend as Index
import ./pawn_sparse_index.bend as Z
import ./pawn_cache.bend as B
import ./pawn_layers.bend as Layers
import ./pawn_profiles.bend as P
import ./pawn_symmetry.bend as Match
import ./pawn_atlas.bend as Atlas
import ./three_man_index.bend as Three
import ./square_range.bend as Range
import ./four_man_layers.bend as G
import ./graph_profiles.bend as Q
import ./board_symmetry.bend as S
import ./wdl_trie.bend as T
import ./king_safety.bend as K

# A reflected slice copies profiles wherever the decoded positions are
# symmetric. Check the move equations directly at all remaining addresses,
# in particular the reserved castling slots.
type Reflection is Data:
  Reflection{code: U32, colors: Bool, castle: Bool, source: Index.Layout, target: Index.Layout}

def source(p: Reflection) -> I.Layout:
  match p:
    case Reflection{_, _, c, s, _}: Z.layout(c, s)

def target(p: Reflection) -> I.Layout:
  match p:
    case Reflection{_, _, c, _, t}: Z.layout(c, t)

def eligible(p: Reflection, k: A.Key) -> Bool:
  match p:
    case Reflection{f, r, c, s, t}: Match.eligible(f, r, c, s, t, k)

def Certified(p: Reflection) -> Data:
  match p:
    case Reflection{f, r, _, _, _}: Atlas.Certified(f, r)

def equal(+p: Reflection, +h: Nat, +k: A.Key, cert: Certified(p), yes: {eligible(p, k) == True{} : Bool}) ->
    {B.slot(source(p), 64, h, k) == B.slot(target(p), 64, h, k) : L.WDL}:
  match p:
    case Reflection{+f, +r, +c, +s, +t}:
      (good, _) = cert
      Match.equal(f, S.inverse(f), r, c, s, t, k, h, 64, good, yes)

def graph(t: Q.Ranks, +w: Nat, s: I.Layout, cache: B.Stock) -> G.Graph:
  Layers.graph(t, w, A.one(), A.zero(), w, s, 64, cache)

def original(+n: Nat, +h: Nat, +w: Nat, +s: I.Layout, +cache: B.Stock, +t: Q.Ranks,
             +fits: {Layers.horizon(n, h) == True{} : Bool}, yes: {P.check(t, graph(t, w, s, cache), t) == True{} : Bool}, sound: B.Sound(cache)) ->
    B.Valid(w, s, 64, h, Q.project(n, t)):
  %P.exact(n, h, graph(t, w, s, cache), t, yes, fits) : B.Valid(w, s, 64, h, _)
  Layers.iterated(t, n, h, w, s, cache, fits, sound)

def vertex(y: Q.Ranks, w: Nat, +s: I.Layout, cache: B.Stock, +k: A.Key) -> G.Graph:
  Layers.vertex(Q.immediate(y), w, s, 64, cache, k, Layers.enabled(s, k))

def child(+s: I.Layout, +h: Nat, +n: Nat, +bit: A.Key, +k: A.Key, +f: Nat, +high: Bool, +x: Q.Ranks,
          good: T.Good(B.slot(s, 64, h), n, bit, k, T.child(high, Q.project(1n+f, x)))) ->
    T.Good(B.slot(s, 64, h), n, bit, k, Q.project(1n+f, Q.child(high, x))):
  %Q.projected_child(1n+f, high, x) : T.Good(B.slot(s, 64, h), n, bit, k, _)
  good

# Without castling both layouts use exactly the same table. Only the
# addresses need to be checked. If a reflection swaps coincident kings
# it may fail the geometric test, but both slots are outside the domain.
def compatible(on: Bool, +p: Reflection, +k: A.Key) -> Bool:
  match on:
    case True{}: True{}
    case False{}: Bool.not(I.candidate(source(p), k)) && Bool.not(I.candidate(target(p), k))

def plane(n: Nat, +bit: A.Key, +k: A.Key, +p: Reflection) -> Bool:
  match n:
    case 0n: compatible(eligible(p, k), p, k)
    case 1n++j:
      +next = A.double(bit)
      plane(j, next, k, p) && plane(j, next, A.combine(k, bit), p)

# A shared address check has the same two possible successes as a
# direct check. Either the placements match or both slots are padding.
def accepted(+on: Bool, +p: Reflection, +k: A.Key,
    witness: Atlas.Evidence(on, I.candidate(source(p), k), I.candidate(target(p), k))) ->
    {compatible(on, p, k) == True{} : Bool}:
  match on witness:
    case True{} _: {==}
    case False{} Inl{yes}:
      %Equal.sym(Bool, False{}, True{}, yes) : {compatible(_, p, k) == True{} : Bool}
      {==}
    case False{} Inr{pair}:
      (l, r) = pair
      %Equal.sym(Bool, I.candidate(source(p), k), False{}, l) :
        {Bool.not(_) && Bool.not(I.candidate(target(p), k)) == True{} : Bool}
      %Equal.sym(Bool, I.candidate(target(p), k), False{}, r) :
        {Bool.not(False{}) && Bool.not(_) == True{} : Bool}
      {==}

def mapped(+n: Nat, +bit: A.Key, +k: A.Key, +f: U32, +r: Bool, +s: Index.Layout, +t: Index.Layout,
           +cert: S.Good(f, S.inverse(f)), +layout: {Atlas.applies(f, r, s, t) == True{} : Bool},
           +ok: {Atlas.check(f, r, n, bit, k) == True{} : Bool}) ->
    {plane(n, bit, k, Reflection{f, r, False{}, s, t}) == True{} : Bool}:
  match n:
    case 0n:
      +p = {Reflection{f, r, False{}, s, t} : Reflection}
      accepted(eligible(p, k), p, k, Atlas.entry(f, r, s, t, k, cert, layout, ok))
    case 1n++j:
      +p = {Reflection{f, r, False{}, s, t} : Reflection}
      +next = A.double(bit)
      +other = A.combine(k, bit)
      +l = Atlas.check(f, r, j, next, k)
      +h = Atlas.check(f, r, j, next, other)
      Range.holds(plane(j, next, k, p), plane(j, next, other, p),
        mapped(j, next, k, f, r, s, t, cert, layout, K.and_left(l, h, ok)),
        mapped(j, next, other, f, r, s, t, cert, layout, K.and_right(l, h, ok)))

def enabled(w: Nat, f: U32, r: Bool, s: Index.Layout, t: Index.Layout) -> Bool:
  Nat.is_eq(w, 19n) && Atlas.applies(f, r, s, t)

def ordinary(on: Bool, w: Nat, p: Reflection) -> Bool:
  match on:
    case True{}: True{}
    case False{}: plane(w, A.one(), A.zero(), p)

def ordinary_exact(+on: Bool, +w: Nat, +f: U32, +r: Bool, +s: Index.Layout, +t: Index.Layout, cert: Atlas.Certified(f, r),
    +eq: {enabled(w, f, r, s, t) == on : Bool},
    yes: {ordinary(on, w, Reflection{f, r, False{}, s, t}) == True{} : Bool}) ->
    {plane(w, A.one(), A.zero(), Reflection{f, r, False{}, s, t}) == True{} : Bool}:
  match on:
    case False{}: yes
    case True{}:
      (+good, grid) = cert
      (+n, proof) = grid
      (size, evidence) = proof
      (ok, _) = evidence
      +width = Nat.is_eq(w, 19n)
      +pair = Atlas.applies(f, r, s, t)
      +depth = Three.clocks_agree(w, 19n, K.and_left(width, pair, eq))
      %Equal.trans(Nat, n, 19n, w, size, Equal.sym(Nat, w, 19n, depth)) :
        {plane(_, A.one(), A.zero(), Reflection{f, r, False{}, s, t}) == True{} : Bool}
      mapped(n, A.one(), A.zero(), f, r, s, t, good, K.and_right(width, pair, eq), ok)

def inactive(+s: I.Layout, +h: Nat, +k: A.Key, no: {Bool.not(I.candidate(s, k)) == True{} : Bool}) ->
    {B.slot(s, 64, h, k) == L.Draw{} : L.WDL}:
  %Equal.sym(Bool, I.candidate(s, k), False{}, K.not_true(I.candidate(s, k), no)) :
    {D.stored(D.gate(_, u => I.allowed(s, k, I.position(s, k, 64, 0n))), u => Value.value(I.position(s, k, 64, h))) == L.Draw{} : L.WDL}
  {==}

def agreement(+on: Bool, +p: Reflection, +h: Nat, +k: A.Key, cert: Certified(p),
              eq: {eligible(p, k) == on : Bool}, +yes: {compatible(on, p, k) == True{} : Bool}) ->
    {B.slot(source(p), 64, h, k) == B.slot(target(p), 64, h, k) : L.WDL}:
  match on:
    case True{}: equal(p, h, k, cert, eq)
    case False{}:
      +a = Bool.not(I.candidate(source(p), k))
      +b = Bool.not(I.candidate(target(p), k))
      %Equal.sym(L.WDL, B.slot(target(p), 64, h, k), L.Draw{}, inactive(target(p), h, k, K.and_right(a, b, yes))) :
        {B.slot(source(p), 64, h, k) == _ : L.WDL}
      inactive(source(p), h, k, K.and_left(a, b, yes))

def transfer(+n: Nat, +bit: A.Key, +k: A.Key, +p: Reflection, +h: Nat, +t: T.Table, +cert: Certified(p),
             +yes: {plane(n, bit, k, p) == True{} : Bool}, original: T.Good(B.slot(source(p), 64, h), n, bit, k, t)) ->
    T.Good(B.slot(target(p), 64, h), n, bit, k, t):
  match n:
    case 0n:
      %agreement(eligible(p, k), p, h, k, cert, {==}, yes) : {t == T.Uniform{_} : T.Table}
      original
    case 1n++j:
      (l, r) = original
      +next = A.double(bit)
      +other = A.combine(k, bit)
      +a = plane(j, next, k, p)
      +b = plane(j, next, other, p)
      (transfer(j, next, k, p, h, T.child(False{}, t), cert, K.and_left(a, b, yes), l),
       transfer(j, next, other, p, h, T.child(True{}, t), cert, K.and_right(a, b, yes), r))

def clear(bit: A.Key, k: A.Key) -> Bool: Atlas.unused(bit, k)

# The patcher must leave whole subtrees unchanged at these cuts.
def Related(n: Nat, untouched: Bool, +bit: A.Key, +k: A.Key, +x: Q.Ranks, +y: Q.Ranks) -> Data:
  match n untouched:
    case _ True{}: {x == y : Q.Ranks}
    case 0n False{}: Unit
    case 1n++j False{}:
      +next = A.double(bit)
      +other = A.combine(k, bit)
      Sigma<&2, &2, Related(j, clear(next, k), next, k, Q.child(False{}, x), Q.child(False{}, y)),
        _ => Related(j, clear(next, other), next, other, Q.child(True{}, x), Q.child(True{}, y))>

def unchanged(+n: Nat, +untouched: Bool, +bit: A.Key, +k: A.Key, +x: Q.Ranks) -> Related(n, untouched, bit, k, x, x):
  match n untouched:
    case _ True{}: {==}
    case 0n False{}: Unit{}
    case 1n++j False{}:
      +next = A.double(bit)
      +other = A.combine(k, bit)
      (unchanged(j, clear(next, k), next, k, Q.child(False{}, x)),
       unchanged(j, clear(next, other), next, other, Q.child(True{}, x)))

def block(known: Bool, n: Nat, bit: A.Key, k: A.Key, p: Reflection) -> Bool:
  match known:
    case True{}: True{}
    case False{}: plane(n, bit, k, p)

def verify(+known: Bool, n: Nat, untouched: Bool, +bit: A.Key, +k: A.Key, +p: Reflection, +w: Nat, +cache: B.Stock, +all: Q.Ranks, +y: Q.Ranks) -> Bool:
  match n untouched:
    case d True{}: block(known, d, bit, k, p)
    case 0n False{}: P.check(all, vertex(y, w, target(p), cache, k), y)
    case 1n++j False{}:
      +next = A.double(bit)
      +other = A.combine(k, bit)
      l r = verify(known, j, clear(next, k), next, k, p, w, cache, all, Q.child(False{}, y)) verify(known, j, clear(next, other), next, other, p, w, cache, all, Q.child(True{}, y))
      l && r

def regular(+n: Nat, +bit: A.Key, +k: A.Key, +f: U32, +r: Bool, +s: Index.Layout, +t: Index.Layout,
            +cert: S.Good(f, S.inverse(f)), +layout: {Atlas.applies(f, r, s, t) == True{} : Bool},
            +rooks: {Atlas.rook(s) && Atlas.rook(t) == True{} : Bool},
            +cuts: {Atlas.spare(n, bit, k) == True{} : Bool}, +ok: {Atlas.check(f, r, n, bit, k) == True{} : Bool}) ->
    {plane(n, bit, k, Reflection{f, r, True{}, s, t}) == True{} : Bool}:
  match n:
    case 0n:
      +p = {Reflection{f, r, True{}, s, t} : Reflection}
      accepted(eligible(p, k), p, k, Atlas.regular(f, r, s, t, k, rooks, cuts, Atlas.entry(f, r, s, t, k, cert, layout, ok)))
    case 1n++j:
      +p = {Reflection{f, r, True{}, s, t} : Reflection}
      +next = A.double(bit)
      +other = A.combine(k, bit)
      +l = Atlas.check(f, r, j, next, k)
      +h = Atlas.check(f, r, j, next, other)
      +a = Atlas.spare(j, next, k)
      +b = Atlas.spare(j, next, other)
      Range.holds(plane(j, next, k, p), plane(j, next, other, p),
        regular(j, next, k, f, r, s, t, cert, layout, rooks, K.and_left(a, b, cuts), K.and_left(l, h, ok)),
        regular(j, next, other, f, r, s, t, cert, layout, rooks, K.and_right(a, b, cuts), K.and_right(l, h, ok)))

# Use the shared geometry only in subtrees that the decoder has
# certified contain no castling slots. All other leaves still go
# through the move equation check on the actual target plane.
def rechecked(+n: Nat, +untouched: Bool, +bit: A.Key, +k: A.Key, +w: Nat, +cache: B.Stock, +all: Q.Ranks, +y: Q.Ranks,
    +f: U32, +r: Bool, +s: Index.Layout, +t: Index.Layout,
    +cert: S.Good(f, S.inverse(f)), +layout: {Atlas.applies(f, r, s, t) == True{} : Bool},
    +rooks: {Atlas.rook(s) && Atlas.rook(t) == True{} : Bool},
    +cuts: {Atlas.cuts(n, untouched, bit, k) == True{} : Bool}, +ok: {Atlas.check(f, r, n, bit, k) == True{} : Bool},
    +yes: {verify(True{}, n, untouched, bit, k, Reflection{f, r, True{}, s, t}, w, cache, all, y) == True{} : Bool}) ->
    {verify(False{}, n, untouched, bit, k, Reflection{f, r, True{}, s, t}, w, cache, all, y) == True{} : Bool}:
  match n untouched:
    case +d True{}: regular(d, bit, k, f, r, s, t, cert, layout, rooks, cuts, ok)
    case 0n False{}: yes
    case 1n++j False{}:
      +p = {Reflection{f, r, True{}, s, t} : Reflection}
      +next = A.double(bit)
      +other = A.combine(k, bit)
      +l = Atlas.check(f, r, j, next, k)
      +h = Atlas.check(f, r, j, next, other)
      +a = Atlas.cuts(j, clear(next, k), next, k)
      +b = Atlas.cuts(j, clear(next, other), next, other)
      +u = Q.child(False{}, y)
      +v = Q.child(True{}, y)
      +x = verify(True{}, j, clear(next, k), next, k, p, w, cache, all, u)
      +z = verify(True{}, j, clear(next, other), next, other, p, w, cache, all, v)
      Range.holds(verify(False{}, j, clear(next, k), next, k, p, w, cache, all, u),
        verify(False{}, j, clear(next, other), next, other, p, w, cache, all, v),
        rechecked(j, clear(next, k), next, k, w, cache, all, u, f, r, s, t, cert, layout, rooks, K.and_left(a, b, cuts), K.and_left(l, h, ok), K.and_left(x, z, yes)),
        rechecked(j, clear(next, other), next, other, w, cache, all, v, f, r, s, t, cert, layout, rooks, K.and_right(a, b, cuts), K.and_right(l, h, ok), K.and_right(x, z, yes)))

def reuse(+w: Nat, f: U32, r: Bool, +s: Index.Layout, +t: Index.Layout) -> Bool:
  enabled(w, f, r, s, t) && (Atlas.rook(s) && Atlas.rook(t))

def reused(+on: Bool, +w: Nat, +f: U32, +r: Bool, +s: Index.Layout, +t: Index.Layout, +cache: B.Stock, +y: Q.Ranks,
           cert: Atlas.Certified(f, r), +eq: {reuse(w, f, r, s, t) == on : Bool},
           yes: {verify(on, w, False{}, A.one(), A.zero(), Reflection{f, r, True{}, s, t}, w, cache, y, y) == True{} : Bool}) ->
    {verify(False{}, w, False{}, A.one(), A.zero(), Reflection{f, r, True{}, s, t}, w, cache, y, y) == True{} : Bool}:
  match on:
    case False{}: yes
    case True{}:
      (+good, grid) = cert
      (+n, proof) = grid
      (size, pair) = proof
      (ok, cuts) = pair
      +width = Nat.is_eq(w, 19n)
      +valid = Atlas.applies(f, r, s, t)
      +flags = Atlas.rook(s) && Atlas.rook(t)
      +base = K.and_left(width && valid, flags, eq)
      +maps = K.and_right(width, valid, base)
      +rooks = K.and_right(width && valid, flags, eq)
      +depth = Three.clocks_agree(w, 19n, K.and_left(width, valid, base))
      +len = Equal.trans(Nat, n, 19n, w, size, Equal.sym(Nat, w, 19n, depth))
      +i = A.one()
      +k = A.zero()
      +safe = Equal.trans(Bool, Atlas.safe(w), Atlas.safe(n), True{},
        Equal.cong(Nat, Bool, d => Atlas.safe(d), w, n, Equal.sym(Nat, n, w, len)), cuts)
      +all = Equal.trans(Bool, Atlas.group(f, r, w), Atlas.group(f, r, n), True{},
        Equal.cong(Nat, Bool, d => Atlas.group(f, r, d), w, n, Equal.sym(Nat, n, w, len)), ok)
      rechecked(w, False{}, i, k, w, cache, y, y, f, r, s, t, good, maps, rooks, safe, all, yes)

def step(+n: Nat, +untouched: Bool, +bit: A.Key, +k: A.Key, +p: Reflection, +w: Nat, +cache: B.Stock, +all: Q.Ranks, +x: Q.Ranks, +y: Q.Ranks,
         +f: Nat, +h: Nat, +cert: Certified(p), +below: {Nat.is_lt(h, 100n) == True{} : Bool},
         original: T.Good(B.slot(source(p), 64, h), n, bit, k, Q.project(1n+f, x)),
         links: Related(n, untouched, bit, k, x, y),
         +yes: {verify(False{}, n, untouched, bit, k, p, w, cache, all, y) == True{} : Bool},
         +prev: B.Valid(w, target(p), 64, 1n+h, Q.project(f, all)), +sound: B.Sound(cache)) ->
    T.Good(B.slot(target(p), 64, h), n, bit, k, Q.project(1n+f, y)):
  match n untouched:
    case +d True{}:
      %links : T.Good(B.slot(target(p), 64, h), d, bit, k, Q.project(1n+f, _))
      transfer(d, bit, k, p, h, Q.project(1n+f, x), cert, yes, original)
    case 0n False{}:
      +s = target(p)
      +v = vertex(y, w, s, cache, k)
      %P.step(f, h, all, v, y, below, yes) : {_ == T.Uniform{B.slot(s, 64, h, k)} : T.Table}
      Layers.vertex_correct(Q.immediate(y), Layers.enabled(s, k), w, s, 64, cache, k, h, Q.project(f, all),
        Equal.sym(Bool, Layers.enabled(s, k), I.enabled(s, k), Layers.enabled_exact(s, k)), below, prev, sound)
    case 1n++j False{}:
      (left, right) = original
      (first, second) = links
      +next = A.double(bit)
      +other = A.combine(k, bit)
      +a = Q.child(False{}, x)
      +b = Q.child(True{}, x)
      +l = Q.child(False{}, y)
      +r = Q.child(True{}, y)
      +u = verify(False{}, j, clear(next, k), next, k, p, w, cache, all, l)
      +v = verify(False{}, j, clear(next, other), next, other, p, w, cache, all, r)
      +s = source(p)
      +t = target(p)
      %Q.children(1n+f, y) : T.Good(B.slot(t, 64, h), 1n+j, bit, k, _)
      T.children(B.slot(t, 64, h), j, bit, k, Q.project(1n+f, l), Q.project(1n+f, r),
        step(j, clear(next, k), next, k, p, w, cache, all, a, l, f, h, cert, below,
          child(s, h, j, next, k, f, False{}, x, left), first, K.and_left(u, v, yes), prev, sound),
        step(j, clear(next, other), next, other, p, w, cache, all, b, r, f, h, cert, below,
          child(s, h, j, next, other, f, True{}, x, right), second, K.and_right(u, v, yes), prev, sound))

def Shared(p: Reflection, w: Nat, x: Q.Ranks, y: Q.Ranks) -> Data:
  match p:
    case Reflection{_, _, False{}, _, _}: {x == y : Q.Ranks}
    case Reflection{_, _, True{}, _, _}: Related(w, False{}, A.one(), A.zero(), x, y)

def shared(+p: Reflection, +w: Nat, +t: Q.Ranks) -> Shared(p, w, t, t):
  match p:
    case Reflection{_, _, False{}, _, _}: {==}
    case Reflection{_, _, True{}, _, _}: unchanged(w, False{}, A.one(), A.zero(), t)

def check(+p: Reflection, +w: Nat, cache: B.Stock, +y: Q.Ranks) -> Bool:
  match p:
    case Reflection{+f, +r, False{}, +s, +t}: ordinary(enabled(w, f, r, s, t), w, p)
    case Reflection{+f, +r, True{}, +s, +t}: verify(reuse(w, f, r, s, t), w, False{}, A.one(), A.zero(), p, w, cache, y, y)

def patched(+n: Nat, +h: Nat, +p: Reflection, +w: Nat, +cache: B.Stock, +x: Q.Ranks, +y: Q.Ranks, +cert: Certified(p),
          +fits: {Layers.horizon(n, h) == True{} : Bool}, +base: {P.check(x, graph(x, w, source(p), cache), x) == True{} : Bool},
          +links: Related(w, False{}, A.one(), A.zero(), x, y), +yes: {verify(False{}, w, False{}, A.one(), A.zero(), p, w, cache, y, y) == True{} : Bool}, +sound: B.Sound(cache)) ->
    B.Valid(w, target(p), 64, h, Q.project(n, y)):
  match n:
    case 0n:
      %Equal.sym(T.Table, Q.project(0n, y), T.Uniform{L.Draw{}}, Q.zero(y)) : B.Valid(w, target(p), 64, h, _)
      Layers.cutoff(w, A.one(), A.zero(), target(p), h, G.not_true(Nat.is_lt(h, 100n), fits))
    case 1n++j:
      +under = Nat.is_lt(h, 100n)
      +tail = Layers.horizon(j, 1n+h)
      step(w, False{}, A.one(), A.zero(), p, w, cache, y, x, y, j, h, cert, K.and_left(under, tail, fits),
        original(1n+j, h, w, source(p), cache, x, fits, base, sound), links, yes,
        patched(j, 1n+h, p, w, cache, x, y, cert, K.and_right(under, tail, fits), base, links, yes, sound), sound)

def valid(+n: Nat, +h: Nat, +p: Reflection, +w: Nat, +cache: B.Stock, +x: Q.Ranks, +y: Q.Ranks, +cert: Certified(p), link: Shared(p, w, x, y),
          +fits: {Layers.horizon(n, h) == True{} : Bool}, +base: {P.check(x, graph(x, w, source(p), cache), x) == True{} : Bool},
          +yes: {check(p, w, cache, y) == True{} : Bool}, +sound: B.Sound(cache)) ->
    B.Valid(w, target(p), 64, h, Q.project(n, y)):
  match p:
    case Reflection{+f, +r, False{}, +s, +t}:
      %link : B.Valid(w, target(p), 64, h, Q.project(n, _))
      transfer(w, A.one(), A.zero(), p, h, Q.project(n, x), cert, ordinary_exact(enabled(w, f, r, s, t), w, f, r, s, t, cert, {==}, yes),
        original(n, h, w, source(p), cache, x, fits, base, sound))
    case Reflection{+f, +r, True{}, +s, +t}:
      patched(n, h, p, w, cache, x, y, cert, fits, base, link,
        reused(reuse(w, f, r, s, t), w, f, r, s, t, cache, y, cert, {==}, yes), sound)
