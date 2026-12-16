import Base
import ./ep_sweep.bend as Local
import ./move_targets.bend as Targets
import ./color_reflection.bend as Reflect
import ./table_address.bend as A
import ./table_layout.bend as I
import ./table_slice.bend as Slice
import ./pawn_cache.bend as B
import ./pawn_index.bend as Index
import ./pawn_reflection.bend as R
import ./pawn_atlas.bend as Atlas
import ./en_passant.bend as EP
import ./board_symmetry.bend as S
import ./three_man_index.bend as Three
import ./five_man_layers.bend as Stream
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
  Local.walk(w, A.one(), A.zero(), w, s, ep, cache, next)

def swept(+w: Nat, +s: I.Layout, +ep: U32, +cache: B.Stock, +next: T.Table, one: B.Valid(w, s, 64, 1n, next), sound: B.Sound(cache)) ->
    B.Valid(w, s, ep, 0n, sweep(w, s, ep, cache, next)):
  %Equal.sym(T.Table,sweep(w,s,ep,cache,next),Stream.sweep(w,A.one(),A.zero(),w,s,ep,cache,0n,next),
    Local.walked(w,A.one(),A.zero(),w,s,ep,cache,next)) : B.Valid(w,s,ep,0n,_)
  Stream.swept(w, A.one(), A.zero(), w, s, ep, cache, 0n, next, {==}, one, sound)

def entry(reuse: Bool, +w: Nat, +l: I.Layout, +r: I.Layout, +ep: U32, +other: U32, +cache: B.Stock, t: T.Table, base: T.Table, book: B.Book) -> B.Book:
  match reuse:
    case True{}: record(w, l, r, ep, other, base, book)
    case False{}:
      +next = t
      +a = sweep(w, l, ep, cache, next)
      +b = sweep(w, r, other, cache, next)
      checked_ep(Fix.same(a, b), w, l, r, ep, other, a, b, book)

def entry_good(+reuse: Bool, +w: Nat, +l: I.Layout, +r: I.Layout, +ep: U32, +other: U32, +cache: B.Stock, +t: T.Table, +base: T.Table, +book: B.Book,
               +eq: {EP.share(l, ep) && EP.share(r, other) == reuse : Bool},
               left: B.Valid(w, l, 64, 0n, base), right: B.Valid(w, r, 64, 0n, base),
               one: B.Valid(w, l, 64, 1n, t), two: B.Valid(w, r, 64, 1n, t),
               +sound: B.Sound(cache), good: B.Good(book)) ->
    B.Good(entry(reuse, w, l, r, ep, other, cache, t, base, book)):
  match reuse:
    case True{}:
      +a = EP.share(l, ep)
      +b = EP.share(r, other)
      recorded(w, l, r, ep, other, base, book, EP.valid(w, l, ep, base, K.and_left(a, b, eq), left),
        EP.valid(w, r, other, base, K.and_right(a, b, eq), right), good)
    case False{}:
      +next = t
      +a = sweep(w, l, ep, cache, next)
      +b = sweep(w, r, other, cache, next)
      ep_good(Fix.same(a, b), w, l, r, ep, other, a, b, book, {==}, swept(w, l, ep, cache, next, one, sound), swept(w, r, other, cache, next, two, sound), good)

def targets(xs: List<&2, U32>, +w: Nat, +l: I.Layout, +r: I.Layout, +cache: B.Stock, +t: T.Table, +base: T.Table, book: B.Book) -> B.Book:
  match xs:
    case Nil{}: book
    case +ep <> rest:
      +other = Reflect.target(ep)
      reuse = EP.share(l, ep) && EP.share(r, other)
      targets(rest, w, l, r, cache, t, base, entry(reuse, w, l, r, ep, other, cache, t, base, book))

def targets_good(+xs: List<&2, U32>, +w: Nat, +l: I.Layout, +r: I.Layout, +cache: B.Stock, +t: T.Table, +base: T.Table, +book: B.Book,
                 +left: B.Valid(w, l, 64, 0n, base), +right: B.Valid(w, r, 64, 0n, base),
                 +one: B.Valid(w, l, 64, 1n, t), +two: B.Valid(w, r, 64, 1n, t),
                 +sound: B.Sound(cache), good: B.Good(book)) ->
    B.Good(targets(xs, w, l, r, cache, t, base, book)):
  match xs:
    case Nil{}: good
    case +ep <> +rest:
      +other = Reflect.target(ep)
      +reuse = EP.share(l, ep) && EP.share(r, other)
      ok = entry_good(reuse, w, l, r, ep, other, cache, t, base, book, {==}, left, right, one, two, sound, good)
      targets_good(rest, w, l, r, cache, t, base, entry(reuse, w, l, r, ep, other, cache, t, base, book), left, right, one, two, sound, ok)

def pair(c: Bool, s: Index.Layout, other: Index.Layout) -> R.Reflection:
  R.Reflection{2, True{}, c, s, other}

def Files() -> Data:
  Sigma<&2, &2, Atlas.Certified(1, False{}), _ => Atlas.Certified(3, True{})>

def Maps() -> Data:
  Sigma<&2, &2, Atlas.Certified(2, True{}), _ => Files()>

# The general solver remains available for partial tables or a rejected
# certificate. Each physical placement gets its own ordinary and EP pages.
def fallback(+w: Nat, p: Index.Layout, q: Index.Layout, +c: Bool, +stock: B.Stock, b: B.Book) -> B.Book:
  +l = {I.Layout{c,I.FixedPawns{p}} : I.Layout}
  +r = {I.Layout{c,I.FixedPawns{q}} : I.Layout}
  a d = Slice.generate(w,l,stock,B.Empty{}) Slice.generate(w,r,stock,B.Empty{})
  B.union(a,B.union(d,b))

def fallback_good(+w: Nat, +p: Index.Layout, +q: Index.Layout, +c: Bool, +stock: B.Stock, +b: B.Book,
    +sound: B.Sound(stock), good: B.Good(b)) -> B.Good(fallback(w,p,q,c,stock,b)):
  +l = {I.Layout{c,I.FixedPawns{p}} : I.Layout}
  +r = {I.Layout{c,I.FixedPawns{q}} : I.Layout}
  +a = Slice.generate(w,l,stock,B.Empty{})
  +d = Slice.generate(w,r,stock,B.Empty{})
  B.union_good(a,B.union(d,b),Slice.generated(w,l,stock,B.Empty{},sound,Unit{}),
    B.union_good(d,b,Slice.generated(w,r,stock,B.Empty{},sound,Unit{}),good))

def extra(also: Bool, w: Nat, p: Index.Layout, q: Index.Layout, c: Bool, stock: B.Stock, b: B.Book) -> B.Book:
  match also:
    case False{}: b
    case True{}: fallback(w,Index.across(p),Index.across(q),c,stock,b)

def added(+also: Bool, +w: Nat, +p: Index.Layout, +q: Index.Layout, +c: Bool, +stock: B.Stock, +b: B.Book,
    sound: B.Sound(stock), good: B.Good(b)) -> B.Good(extra(also,w,p,q,c,stock,b)):
  match also:
    case False{}: good
    case True{}: fallback_good(w,Index.across(p),Index.across(q),c,stock,b,sound,good)

def generate(also: Bool, +w: Nat, +c: Bool, +s: Index.Layout, +other: Index.Layout, +cache: B.Stock, book: B.Book) -> B.Book:
  extra(also,w,s,other,c,cache,fallback(w,s,other,c,cache,book))

def generated(+also: Bool, +w: Nat, +c: Bool, +s: Index.Layout, +other: Index.Layout, +cache: B.Stock, +book: B.Book,
    +sound: B.Sound(cache), good: B.Good(book)) -> B.Good(generate(also,w,c,s,other,cache,book)):
  added(also,w,s,other,c,cache,fallback(w,s,other,c,cache,book),sound,fallback_good(w,s,other,c,cache,book,sound,good))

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
