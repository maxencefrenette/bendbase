import Base
import ./move_targets.bend as Targets
import ./pawn_layers.bend as Layers
import ./four_man_layers.bend as G
import ./profile_projection.bend as Project
import ./array_audit.bend as Audit
import ./color_reflection.bend as Reflect
import ./table_address.bend as A
import ./table_layout.bend as I
import ./table_slice.bend as Slice
import ./pawn_cache.bend as B
import ./pawn_index.bend as Index
import ./pawn_reflection.bend as R
import ./pawn_atlas.bend as Atlas
import ./pawn_castling.bend as Castle
import ./en_passant.bend as EP
import ./board_symmetry.bend as S
import ./three_man_index.bend as Three
import ./five_man_layers.bend as Stream
import ./pawn_profiles.bend as P
import ./graph_profiles.bend as Q
import ./wdl_trie.bend as T
import ./packed_wdl.bend as Pack
import ./table_convergence.bend as Fix
import ./king_safety.bend as K

# The directory keeps both physical pawn placements and en-passant targets.
# Their aligned mobile addresses point into one packed WDL table.
def record(+w: Nat, +l: I.Layout, +r: I.Layout, +ep: U32, +other: U32, +t: T.Table, book: B.Book) -> B.Book:
  base = Slice.put(I.slice_id(l), ep, B.Slice{w, l, ep, t}, book)
  Slice.put(I.slice_id(r), other, B.ReflectedSlice{w, r, other, t}, base)

def recorded(+w: Nat, +l: I.Layout, +r: I.Layout, +ep: U32, +other: U32, +t: T.Table, +book: B.Book,
    left: B.Valid(w, l, ep, 0n, t), right: B.Valid(w, r, other, 0n, t), good: B.Good(book)) -> B.Good(record(w, l, r, ep, other, t, book)):
  +e = {B.Slice{w, l, ep, t} : B.Entry}
  +b = Slice.put(I.slice_id(l), ep, e, book)
  ok = Slice.put_good(I.slice_id(l), ep, e, book, left, good)
  Slice.put_good(I.slice_id(r), other, B.ReflectedSlice{w, r, other, t}, b, right, ok)

def store(+w: Nat, l: I.Layout, r: I.Layout, ep: U32, other: U32, t: T.Table, book: B.Book) -> B.Book:
  record(w, l, r, ep, other, Pack.compact(t, w), book)

def stored(+w: Nat, +l: I.Layout, +r: I.Layout, +ep: U32, +other: U32, +t: T.Table, +book: B.Book,
    left: B.Valid(w, l, ep, 0n, t), right: B.Valid(w, r, other, 0n, t), good: B.Good(book)) -> B.Good(store(w, l, r, ep, other, t, book)):
  recorded(w, l, r, ep, other, Pack.compact(t, w), book, Pack.valid(B.slot(l, ep, 0n), t, w, A.one(), A.zero(), left),
    Pack.valid(B.slot(r, other, 0n), t, w, A.one(), A.zero(), right), good)

def checked_ep(same: Bool, +w: Nat, +l: I.Layout, +r: I.Layout, +ep: U32, +other: U32, a: T.Table, b: T.Table, book: B.Book) -> B.Book:
  match same:
    case True{}: store(w, l, r, ep, other, a, book)
    case False{}: Slice.store(I.slice_id(r), w, r, other, b, Slice.store(I.slice_id(l), w, l, ep, a, book))

def substitute(+w: Nat, +s: I.Layout, +ep: U32, +a: T.Table, +b: T.Table, eq: {a == b : T.Table}, valid: B.Valid(w, s, ep, 0n, b)) -> B.Valid(w, s, ep, 0n, a):
  %Equal.sym(T.Table, a, b, eq) : B.Valid(w, s, ep, 0n, _)
  valid

def ep_good(+same: Bool, +w: Nat, +l: I.Layout, +r: I.Layout, +ep: U32, +other: U32, +a: T.Table, +b: T.Table, +book: B.Book,
    eq: {Fix.same(a, b) == same : Bool}, left: B.Valid(w, l, ep, 0n, a), right: B.Valid(w, r, other, 0n, b), good: B.Good(book)) ->
    B.Good(checked_ep(same, w, l, r, ep, other, a, b, book)):
  match same:
    case False{}:
      +base = Slice.store(I.slice_id(l), w, l, ep, a, book)
      Slice.stored(I.slice_id(r), w, r, other, b, base, right, Slice.stored(I.slice_id(l), w, l, ep, a, book, left, good))
    case True{}:
      valid = substitute(w, r, other, a, b, Fix.same_exact(a, b, eq), right)
      stored(w, l, r, ep, other, a, book, left, valid, good)

def sweep(+w: Nat, s: I.Layout, ep: U32, cache: B.Stock, next: T.Table) -> T.Table:
  Stream.sweep(w, A.one(), A.zero(), w, s, ep, cache, 0n, next)

def swept(+w: Nat, +s: I.Layout, +ep: U32, +cache: B.Stock, +next: T.Table, one: B.Valid(w, s, 64, 1n, next), sound: B.Sound(cache)) ->
    B.Valid(w, s, ep, 0n, sweep(w, s, ep, cache, next)):
  Stream.swept(w, A.one(), A.zero(), w, s, ep, cache, 0n, next, {==}, one, sound)

def entry(reuse: Bool, +w: Nat, +l: I.Layout, +r: I.Layout, +ep: U32, +other: U32, +cache: B.Stock, t: Q.Ranks, base: T.Table, book: B.Book) -> B.Book:
  match reuse:
    case True{}: record(w, l, r, ep, other, base, book)
    case False{}:
      +next = Q.project(99n, t)
      +a +b = sweep(w, l, ep, cache, next) sweep(w, r, other, cache, next)
      checked_ep(Fix.same(a, b), w, l, r, ep, other, a, b, book)

def entry_good(+reuse: Bool, +w: Nat, +l: I.Layout, +r: I.Layout, +ep: U32, +other: U32, +cache: B.Stock, +t: Q.Ranks, +base: T.Table, +book: B.Book,
               +eq: {EP.share(l, ep) && EP.share(r, other) == reuse : Bool},
               left: B.Valid(w, l, 64, 0n, base), right: B.Valid(w, r, 64, 0n, base),
               one: B.Valid(w, l, 64, 1n, Q.project(99n, t)), two: B.Valid(w, r, 64, 1n, Q.project(99n, t)),
               +sound: B.Sound(cache), good: B.Good(book)) ->
    B.Good(entry(reuse, w, l, r, ep, other, cache, t, base, book)):
  match reuse:
    case True{}:
      +a = EP.share(l, ep)
      +b = EP.share(r, other)
      recorded(w, l, r, ep, other, base, book, EP.valid(w, l, ep, base, K.and_left(a, b, eq), left),
        EP.valid(w, r, other, base, K.and_right(a, b, eq), right), good)
    case False{}:
      +next = Q.project(99n, t)
      +a = sweep(w, l, ep, cache, next)
      +b = sweep(w, r, other, cache, next)
      ep_good(Fix.same(a, b), w, l, r, ep, other, a, b, book, {==}, swept(w, l, ep, cache, next, one, sound), swept(w, r, other, cache, next, two, sound), good)

def targets(xs: List<&2, U32>, +w: Nat, +l: I.Layout, +r: I.Layout, +cache: B.Stock, +t: Q.Ranks, +base: T.Table, book: B.Book) -> B.Book:
  match xs:
    case Nil{}: book
    case +ep <> rest:
      +other = Reflect.target(ep)
      reuse = EP.share(l, ep) && EP.share(r, other)
      targets(rest, w, l, r, cache, t, base, entry(reuse, w, l, r, ep, other, cache, t, base, book))

def targets_good(+xs: List<&2, U32>, +w: Nat, +l: I.Layout, +r: I.Layout, +cache: B.Stock, +t: Q.Ranks, +base: T.Table, +book: B.Book,
                 +left: B.Valid(w, l, 64, 0n, base), +right: B.Valid(w, r, 64, 0n, base),
                 +one: B.Valid(w, l, 64, 1n, Q.project(99n, t)), +two: B.Valid(w, r, 64, 1n, Q.project(99n, t)),
                 +sound: B.Sound(cache), good: B.Good(book)) ->
    B.Good(targets(xs, w, l, r, cache, t, base, book)):
  match xs:
    case Nil{}: good
    case +ep <> +rest:
      +other = Reflect.target(ep)
      +reuse = EP.share(l, ep) && EP.share(r, other)
      ok = entry_good(reuse, w, l, r, ep, other, cache, t, base, book, {==}, left, right, one, two, sound, good)
      targets_good(rest, w, l, r, cache, t, base, entry(reuse, w, l, r, ep, other, cache, t, base, book), left, right, one, two, sound, ok)

def save(+w: Nat, +l: I.Layout, +r: I.Layout, cache: B.Stock, book: B.Book, +t: Q.Ranks, +base: T.Table) -> B.Book:
  targets(I.ep_targets(l), w, l, r, cache, t, base, record(w, l, r, 64, 64, base, book))

def saved(+w: Nat, +l: I.Layout, +r: I.Layout, +cache: B.Stock, +book: B.Book, +t: Q.Ranks,
          left: B.Valid(w, l, 64, 0n, Q.project(100n, t)), right: B.Valid(w, r, 64, 0n, Q.project(100n, t)),
          one: B.Valid(w, l, 64, 1n, Q.project(99n, t)), two: B.Valid(w, r, 64, 1n, Q.project(99n, t)),
          sound: B.Sound(cache), good: B.Good(book)) -> B.Good(save(w, l, r, cache, book, t, Project.project(w, t))):
  +base = Project.project(w, t)
  +a = Project.valid(B.slot(l, 64, 0n), w, A.one(), A.zero(), t, left)
  +b = Project.valid(B.slot(r, 64, 0n), w, A.one(), A.zero(), t, right)
  targets_good(I.ep_targets(l), w, l, r, cache, t, base, record(w, l, r, 64, 64, base, book), a, b, one, two, sound, recorded(w, l, r, 64, 64, base, book, a, b, good))

def finish(ok: Bool, +w: Nat, +l: I.Layout, +r: I.Layout, +cache: B.Stock, book: B.Book, +t: Q.Ranks, +base: T.Table) -> B.Book:
  match ok:
    case True{}: save(w, l, r, cache, book, t, base)
    case False{}: Slice.generate(w, r, cache, Slice.generate(w, l, cache, book))

def finished(+ok: Bool, +w: Nat, +p: R.Reflection, +cache: B.Stock, +book: B.Book, +t: Q.Ranks, +cert: R.Certified(p),
    +eq: {P.check(t, R.graph(w, R.source(p), cache), t) && R.check(p, w, cache, t) == ok : Bool}, +sound: B.Sound(cache), good: B.Good(book)) ->
    B.Good(finish(ok, w, R.source(p), R.target(p), cache, book, t, Project.project(w, t))):
  match ok:
    case False{}:
      +l = R.source(p)
      +r = R.target(p)
      Slice.generated(w, r, cache, Slice.generate(w, l, cache, book), sound, Slice.generated(w, l, cache, book, sound, good))
    case True{}:
      +l = R.source(p)
      +r = R.target(p)
      +a = P.check(t, R.graph(w, l, cache), t)
      +b = R.check(p, w, cache, t)
      +left = K.and_left(a, b, eq)
      +right = K.and_right(a, b, eq)
      saved(w, l, r, cache, book, t,
        R.original(100n, 0n, w, l, cache, t, {==}, left, sound),
        R.valid(100n, 0n, p, w, cache, t, t, cert, R.shared(p, w, t), {==}, left, right, sound),
        R.original(99n, 1n, w, l, cache, t, {==}, left, sound), R.valid(99n, 1n, p, w, cache, t, t, cert, R.shared(p, w, t), {==}, left, right, sound), sound, good)

def pair(c: Bool, s: Index.Layout, other: Index.Layout) -> R.Reflection:
  R.Reflection{2, True{}, c, s, other}

def Files() -> Data:
  Sigma<&2, &2, Atlas.Certified(1, False{}), _ => Atlas.Certified(3, True{})>

def Maps() -> Data:
  Sigma<&2, &2, Atlas.Certified(2, True{}), _ => Files()>

# The two additional copies use a file flip, with and without color
# reversal. Check both against the original, so reuse cannot form a cycle.
def across(+a: R.Reflection, +b: R.Reflection, root: Bool, +w: Nat, +cache: B.Stock, book: B.Book, +y: Q.Ranks, base: T.Table) -> B.Book:
  l r = R.check(a, w, cache, y) R.check(b, w, cache, y)
  finish(root && (l && r), w, R.target(a), R.target(b), cache, book, y, base)

def copied(+ok: Bool, +a: R.Reflection, +b: R.Reflection, +w: Nat, +cache: B.Stock, +book: B.Book, +x: Q.Ranks, +y: Q.Ranks,
           +ac: R.Certified(a), +bc: R.Certified(b), +ax: R.Shared(a, w, x, y), +bx: R.Shared(b, w, x, y), +same: {R.source(a) == R.source(b) : I.Layout},
           +eq: {P.check(x, R.graph(w, R.source(a), cache), x) && (R.check(a, w, cache, y) && R.check(b, w, cache, y)) == ok : Bool},
           +sound: B.Sound(cache), good: B.Good(book)) ->
    B.Good(finish(ok, w, R.target(a), R.target(b), cache, book, y, Project.project(w, y))):
  match ok:
    case False{}:
      +l = R.target(a)
      +r = R.target(b)
      Slice.generated(w, r, cache, Slice.generate(w, l, cache, book), sound, Slice.generated(w, l, cache, book, sound, good))
    case True{}:
      +l = R.target(a)
      +r = R.target(b)
      +base = P.check(x, R.graph(w, R.source(a), cache), x)
      +m = R.check(a, w, cache, y)
      +n = R.check(b, w, cache, y)
      +first = K.and_left(base, m && n, eq)
      +other = Equal.trans(Bool, P.check(x, R.graph(w, R.source(b), cache), x), base, True{},
        Equal.cong(I.Layout, Bool, u => P.check(x, R.graph(w, u, cache), x), R.source(b), R.source(a), Equal.sym(I.Layout, R.source(a), R.source(b), same)), first)
      +copies = K.and_right(base, m && n, eq)
      +left = K.and_left(m, n, copies)
      +right = K.and_right(m, n, copies)
      saved(w, l, r, cache, book, y,
        R.valid(100n, 0n, a, w, cache, x, y, ac, ax, {==}, first, left, sound),
        R.valid(100n, 0n, b, w, cache, x, y, bc, bx, {==}, other, right, sound),
        R.valid(99n, 1n, a, w, cache, x, y, ac, ax, {==}, first, left, sound), R.valid(99n, 1n, b, w, cache, x, y, bc, bx, {==}, other, right, sound), sound, good)

# All four reflected layouts can point to one clock-zero table. A file
# reflection with castling rights has patched profiles and needs its own.
def reflected(c: Bool, w: Nat, y: Q.Ranks, base: T.Table) -> T.Table:
  match c:
    case False{}: base
    case True{}: Project.project(w, y)

def projected(+moves: Targets.Table, +c: Bool, +w: Nat, +u: Index.Layout, +cache: B.Stock, +x: Q.Ranks) ->
    {reflected(c, w, Castle.patch(moves, c, w, u, cache, x), Project.project(w, x)) == Project.project(w, Castle.patch(moves, c, w, u, cache, x)) : T.Table}:
  match c:
    case False{}: {==}
    case True{}: {==}

def extra(+moves: Targets.Table, also: Bool, root: Bool, +w: Nat, +c: Bool, +s: Index.Layout, other: Index.Layout, +cache: B.Stock, book: B.Book, +x: Q.Ranks, base: T.Table) -> B.Book:
  match also:
    case False{}: book
    case True{}:
      +u = Index.across(s)
      a = {R.Reflection{1, False{}, c, s, u} : R.Reflection}
      b = {R.Reflection{3, True{}, c, s, Index.across(other)} : R.Reflection}
      +y = Castle.patch(moves, c, w, u, cache, x)
      across(a, b, root, w, cache, book, y, reflected(c, w, y, base))

def linked(+moves: Targets.Table, +f: U32, +r: Bool, +c: Bool, +w: Nat, +s: Index.Layout, +t: Index.Layout, +u: Index.Layout, +cache: B.Stock, +x: Q.Ranks) ->
    R.Shared(R.Reflection{f, r, c, s, t}, w, x, Castle.patch(moves, c, w, u, cache, x)):
  match c:
    case False{}: {==}
    case True{}: Castle.patched(moves, w, u, cache, x)

def added(+moves: Targets.Table, +also: Bool, +w: Nat, +c: Bool, +s: Index.Layout, +other: Index.Layout, +cache: B.Stock, +book: B.Book, +x: Q.Ranks,
          cert: Files(), sound: B.Sound(cache), good: B.Good(book)) ->
    B.Good(extra(moves, also, P.check(x, R.graph(w, R.source(pair(c, s, other)), cache), x), w, c, s, other, cache, book, x, Project.project(w, x))):
  match also:
    case False{}: good
    case True{}:
      (ac, bc) = cert
      +u = Index.across(s)
      +a = {R.Reflection{1, False{}, c, s, u} : R.Reflection}
      +b = {R.Reflection{3, True{}, c, s, Index.across(other)} : R.Reflection}
      +y = Castle.patch(moves, c, w, u, cache, x)
      +base = P.check(x, R.graph(w, R.source(a), cache), x)
      %Equal.sym(T.Table, reflected(c, w, y, Project.project(w, x)), Project.project(w, y), projected(moves, c, w, u, cache, x)) :
        B.Good(across(a, b, base, w, cache, book, y, _))
      copied(base && (R.check(a, w, cache, y) && R.check(b, w, cache, y)), a, b, w, cache, book, x, y, ac, bc,
        linked(moves, 1, False{}, c, w, s, u, u, cache, x), linked(moves, 3, True{}, c, w, s, Index.across(other), u, cache, x), {==}, {==}, sound, good)

def assemble(+moves: Targets.Table, also: Bool, +w: Nat, +c: Bool, +s: Index.Layout, +other: Index.Layout, +cache: B.Stock, book: B.Book, +gl: G.Graph) -> B.Book:
  +p = pair(c, s, other)
  +r = P.proposal(gl, w, P.mobile(s))
  +t = Audit.ranks(r)
  +a = Audit.passed(r)
  b = R.check(p, w, cache, t)
  +base = Project.project(w, t)
  done = finish(a && b, w, R.source(p), R.target(p), cache, book, t, base)
  extra(moves, also, a, w, c, s, other, cache, done, t, base)

def generate(+moves: Targets.Table, also: Bool, +w: Nat, +c: Bool, +s: Index.Layout, +other: Index.Layout, +cache: B.Stock, book: B.Book) -> B.Book:
  gl = Layers.grow(moves, w, A.one(), A.zero(), w, R.source(pair(c, s, other)), 64, cache)
  assemble(moves, also, w, c, s, other, cache, book, gl)

def generated(+moves: Targets.Table, +also: Bool, +w: Nat, +c: Bool, +s: Index.Layout, +other: Index.Layout, +cache: B.Stock, +book: B.Book, cert: Maps(), valid: Targets.Good(64n, moves), +sound: B.Sound(cache), good: B.Good(book)) ->
    B.Good(generate(moves, also, w, c, s, other, cache, book)):
  (colors, files) = cert
  +p = pair(c, s, other)
  +gl = R.graph(w, R.source(p), cache)
  +r = P.proposal(gl, w, P.mobile(s))
  +t = Audit.ranks(r)
  +b = R.check(p, w, cache, t)
  +base = Project.project(w, t)
  %Equal.sym(G.Graph, Layers.grow(moves, w, A.one(), A.zero(), w, R.source(p), 64, cache), gl,
    Layers.grown(moves, w, A.one(), A.zero(), w, R.source(p), 64, cache, valid)) :
    B.Good(assemble(moves, also, w, c, s, other, cache, book, _))
  %P.proposed(gl, w, P.mobile(s)) : B.Good(extra(moves, also, _, w, c, s, other, cache, finish(_ && b, w, R.source(p), R.target(p), cache, book, t, base), t, base))
  +ok = P.check(t, gl, t) && b
  +done = finish(ok, w, R.source(p), R.target(p), cache, book, t, base)
  added(moves, also, w, c, s, other, cache, done, t, files, sound, finished(ok, w, p, cache, book, t, colors, {==}, sound, good))

# Check the finite board maps once, before sharing them across all files.
def depth(xs: List<&2, Index.Layout>) -> Nat:
  match xs:
    case Nil{}: 0n
    case _ <> _: 64n

def enabled(+n: Nat) -> Bool:
  a b = S.checked(n) Atlas.prepare(Nat.min(n, 19n))
  Nat.is_eq(n, 64n) && (a && b)

# Build the destination lists and sliding-piece rays outside the file
# split. All workers borrow these same immutable pages.
type Mode is Data:
  Single{}
  Shared{targets: Targets.Table}

def prepare(on: Bool, w: Nat) -> Mode:
  match on:
    case False{}: Single{}
    case True{}: Shared{Targets.table(Nat.min(w, 6n))}

def Certified(mode: Mode) -> Data:
  match mode:
    case Single{}: Unit
    case Shared{moves}: Sigma<&2, &2, Maps(), _ => Targets.Good(64n, moves)>

def maps(+n: Nat, +eq: {enabled(n) == True{} : Bool}) -> Maps():
  +size = Nat.is_eq(n, 64n)
  +geo = S.checked(n)
  +d = Nat.min(n, 19n)
  +plane = Atlas.prepare(d)
  +depth_ok = Three.clocks_agree(n, 64n, K.and_left(size, geo && plane, eq))
  +both = K.and_right(size, geo && plane, eq)
  +checked = K.and_left(geo, plane, both)
  +grid = K.and_right(geo, plane, both)
  +full = Atlas.size(n, depth_ok)
  +first = Atlas.group(2, True{}, d)
  +second = Atlas.group(1, False{}, d)
  +third = Atlas.group(3, True{}, d)
  +safe = Atlas.safe(d)
  +front = K.and_left(first && safe, second && third, grid)
  +files = K.and_right(first && safe, second && third, grid)
  +cuts = K.and_right(first, safe, front)
  ((S.certified(n, depth_ok, 2, {==}, checked), (d, (full, (K.and_left(first, safe, front), cuts)))),
   ((S.certified(n, depth_ok, 1, {==}, checked), (d, (full, (K.and_left(second, third, files), cuts)))),
    (S.certified(n, depth_ok, 3, {==}, checked), (d, (full, (K.and_right(second, third, files), cuts))))))

def certified(+on: Bool, +n: Nat, +w: Nat, +eq: {enabled(n) == on : Bool}) -> Certified(prepare(on, w)):
  match on:
    case False{}: Unit{}
    case True{}: (maps(n, eq), Targets.valid(Nat.min(w, 6n)))
