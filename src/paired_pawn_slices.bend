import Base
import ./color_reflection.bend as Reflect
import ./table_address.bend as A
import ./table_layout.bend as I
import ./table_slice.bend as Slice
import ./pawn_cache.bend as B
import ./pawn_layers.bend as S
import ./four_man_layers.bend as G
import ./five_man_layers.bend as Stream
import ./pawn_profiles.bend as P
import ./graph_profiles.bend as Q
import ./wdl_trie.bend as T
import ./packed_wdl.bend as Pack
import ./table_convergence.bend as Fix
import ./king_safety.bend as K

# The directory keeps both physical pawn placements and en-passant targets.
# Their aligned mobile addresses point into one packed WDL table.
def store(+w: Nat, +l: I.Layout, +r: I.Layout, +ep: U32, +other: U32, t: T.Table, book: B.Book) -> B.Book:
  +packed = Pack.compact(t, w)
  base = Slice.put(I.slice_id(l), ep, B.Slice{w, l, ep, packed}, book)
  Slice.put(I.slice_id(r), other, B.ReflectedSlice{w, r, other, packed}, base)

def stored(+w: Nat, +l: I.Layout, +r: I.Layout, +ep: U32, +other: U32, +t: T.Table, +book: B.Book,
    left: B.Valid(w, l, ep, 0n, t), right: B.Valid(w, r, other, 0n, t), good: B.Good(book)) -> B.Good(store(w, l, r, ep, other, t, book)):
  +packed = Pack.compact(t, w)
  +e = {B.Slice{w, l, ep, packed} : B.Entry}
  +b = Slice.put(I.slice_id(l), ep, e, book)
  ok = Slice.put_good(I.slice_id(l), ep, e, book, Pack.valid(B.slot(l, ep, 0n), t, w, A.one(), A.zero(), left), good)
  Slice.put_good(I.slice_id(r), other, B.ReflectedSlice{w, r, other, packed}, b, Pack.valid(B.slot(r, other, 0n), t, w, A.one(), A.zero(), right), ok)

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

def targets(xs: List<&2, U32>, +w: Nat, +l: I.Layout, +r: I.Layout, +cache: B.Stock, +next: T.Table, book: B.Book) -> B.Book:
  match xs:
    case Nil{}: book
    case +ep <> rest:
      +other = Reflect.target(ep)
      +a +b = sweep(w, l, ep, cache, next) sweep(w, r, other, cache, next)
      targets(rest, w, l, r, cache, next, checked_ep(Fix.same(a, b), w, l, r, ep, other, a, b, book))

def targets_good(+xs: List<&2, U32>, +w: Nat, +l: I.Layout, +r: I.Layout, +cache: B.Stock, +next: T.Table, +book: B.Book,
    +one: B.Valid(w, l, 64, 1n, next), +two: B.Valid(w, r, 64, 1n, next), +sound: B.Sound(cache), good: B.Good(book)) ->
    B.Good(targets(xs, w, l, r, cache, next, book)):
  match xs:
    case Nil{}: good
    case +ep <> +rest:
      +other = Reflect.target(ep)
      +a = sweep(w, l, ep, cache, next)
      +b = sweep(w, r, other, cache, next)
      +eq = Fix.same(a, b)
      ok = ep_good(eq, w, l, r, ep, other, a, b, book, {==}, swept(w, l, ep, cache, next, one, sound), swept(w, r, other, cache, next, two, sound), good)
      targets_good(rest, w, l, r, cache, next, checked_ep(eq, w, l, r, ep, other, a, b, book), one, two, sound, ok)

def graph(+w: Nat, s: I.Layout, cache: B.Stock) -> G.Graph:
  S.graph(w, A.one(), A.zero(), w, s, 64, cache)

def valid(+n: Nat, +h: Nat, +w: Nat, +s: I.Layout, +cache: B.Stock, +t: Q.Ranks,
    +fits: {S.horizon(n, h) == True{} : Bool}, yes: {P.check(t, graph(w, s, cache), t) == True{} : Bool}, sound: B.Sound(cache)) ->
    B.Valid(w, s, 64, h, Q.project(n, t)):
  %P.exact(n, h, graph(w, s, cache), t, yes, fits) : B.Valid(w, s, 64, h, _)
  S.iterated(n, h, w, s, cache, fits, sound)

def finish(ok: Bool, +w: Nat, +l: I.Layout, +r: I.Layout, +cache: B.Stock, book: B.Book, +t: Q.Ranks) -> B.Book:
  match ok:
    case True{}: targets(I.ep_targets(l), w, l, r, cache, Q.project(99n, t), store(w, l, r, 64, 64, Q.project(100n, t), book))
    case False{}: Slice.generate(w, r, cache, Slice.generate(w, l, cache, book))

def finished(+ok: Bool, +w: Nat, +l: I.Layout, +r: I.Layout, +cache: B.Stock, +book: B.Book, +t: Q.Ranks,
    +eq: {P.check(t, graph(w, l, cache), t) && P.check(t, graph(w, r, cache), t) == ok : Bool}, +sound: B.Sound(cache), good: B.Good(book)) ->
    B.Good(finish(ok, w, l, r, cache, book, t)):
  match ok:
    case False{}:
      Slice.generated(w, r, cache, Slice.generate(w, l, cache, book), sound, Slice.generated(w, l, cache, book, sound, good))
    case True{}:
      +a = P.check(t, graph(w, l, cache), t)
      +b = P.check(t, graph(w, r, cache), t)
      +left = K.and_left(a, b, eq)
      +right = K.and_right(a, b, eq)
      +zero = Q.project(100n, t)
      ok_book = stored(w, l, r, 64, 64, zero, book, valid(100n, 0n, w, l, cache, t, {==}, left, sound), valid(100n, 0n, w, r, cache, t, {==}, right, sound), good)
      targets_good(I.ep_targets(l), w, l, r, cache, Q.project(99n, t), store(w, l, r, 64, 64, zero, book),
        valid(99n, 1n, w, l, cache, t, {==}, left, sound), valid(99n, 1n, w, r, cache, t, {==}, right, sound), sound, ok_book)

def generate(+w: Nat, +l: I.Layout, +r: I.Layout, +cache: B.Stock, book: B.Book) -> B.Book:
  +gl = graph(w, l, cache)
  +t = P.proposal(gl, w)
  a b = P.check(t, gl, t) P.check(t, graph(w, r, cache), t)
  finish(a && b, w, l, r, cache, book, t)

def generated(+w: Nat, +l: I.Layout, +r: I.Layout, +cache: B.Stock, +book: B.Book, sound: B.Sound(cache), good: B.Good(book)) ->
    B.Good(generate(w, l, r, cache, book)):
  +gl = graph(w, l, cache)
  +t = P.proposal(gl, w)
  finished(P.check(t, gl, t) && P.check(t, graph(w, r, cache), t), w, l, r, cache, book, t, {==}, sound, good)
