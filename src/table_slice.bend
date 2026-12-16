import Base
import ./five_man_index.bend as Index
import ./five_man_layers.bend as Stream
import ./pawn_cache.bend as B
import ./pawn_layers.bend as Cached
import ./pawn_convergence.bend as Profiles
import ./table_address.bend as Addr
import ./table_layout.bend as Layout
import ./wdl_trie.bend as T
import ./packed_wdl.bend as Pack

def put(+id: Index.Slice, +ep: U32, entry: B.Entry, book: B.Book) -> B.Book:
  B.insert(Index.directory_width(id), Index.plane_key(id, ep), entry, book)

def put_good(+id: Index.Slice, +ep: U32, +entry: B.Entry, +book: B.Book, valid: B.ValidEntry(entry), good: B.Good(book)) -> B.Good(put(id, ep, entry, book)):
  B.inserted(Index.directory_width(id), Index.plane_key(id, ep), entry, book, valid, good)

def store(+id: Index.Slice, +w: Nat, s: Layout.Layout, +ep: U32, t: T.Table, book: B.Book) -> B.Book:
  put(id, ep, B.Slice{w, s, ep, Pack.compact(t, w)}, book)

def stored(+id: Index.Slice, +w: Nat, +s: Layout.Layout, +ep: U32, +t: T.Table, +book: B.Book,
           valid: B.Valid(w, s, ep, 0n, t), good: B.Good(book)) -> B.Good(store(id, w, s, ep, t, book)):
  put_good(id, ep, B.Slice{w, s, ep, Pack.compact(t, w)}, book, Pack.valid(B.slot(s, ep, 0n), t, w, Addr.one(), Addr.zero(), valid), good)

# An en passant right expires on the reply. Every target gets one clock-zero
# sweep using the ordinary clock-one table. The ordinary plane always exists.
def planes(eps: List<&2, U32>, +id: Index.Slice, +w: Nat, +s: Layout.Layout, +cache: B.Stock,
           +next: T.Table, ordinary: T.Table, book: B.Book) -> B.Book:
  match eps:
    case Nil{}: store(id, w, s, 64, ordinary, book)
    case +ep <> rest:
      t = Stream.sweep(w, Addr.one(), Addr.zero(), w, s, ep, cache, 0n, next)
      planes(rest, id, w, s, cache, next, ordinary, store(id, w, s, ep, t, book))

def planes_good(+eps: List<&2, U32>, +id: Index.Slice, +w: Nat, +s: Layout.Layout, +cache: B.Stock,
                +next: T.Table, +ordinary: T.Table, +book: B.Book, +sound: B.Sound(cache),
                +one: B.Valid(w, s, 64, 1n, next), zero: B.Valid(w, s, 64, 0n, ordinary), good: B.Good(book)) ->
    B.Good(planes(eps, id, w, s, cache, next, ordinary, book)):
  match eps:
    case Nil{}: stored(id, w, s, 64, ordinary, book, zero, good)
    case +ep <> +rest:
      +t = Stream.sweep(w, Addr.one(), Addr.zero(), w, s, ep, cache, 0n, next)
      valid = Stream.swept(w, Addr.one(), Addr.zero(), w, s, ep, cache, 0n, next, {==}, one, sound)
      planes_good(rest, id, w, s, cache, next, ordinary, store(id, w, s, ep, t, book), sound, one, zero,
        stored(id, w, s, ep, t, book, valid, good))

# Reuse one move graph through clock zero when it fits. Wider slices build
# and score each vertex in the same sweep to bound temporary storage.
def build(reuse: Bool, +w: Nat, +s: Layout.Layout, +cache: B.Stock, book: B.Book) -> B.Book:
  match reuse:
    case True{}:
      +g = Cached.graph(Cached.always(), w, Addr.one(), Addr.zero(), w, s, 64, cache)
      +next = Profiles.layers(99n, 1n, g)
      planes(Layout.ep_targets(s), Layout.slice_id(s), w, s, cache, next, Cached.sweep(0n, next, g), book)
    case False{}:
      +next = Stream.layers(99n, 1n, w, s, cache)
      ordinary = Stream.sweep(w, Addr.one(), Addr.zero(), w, s, 64, cache, 0n, next)
      planes(Layout.ep_targets(s), Layout.slice_id(s), w, s, cache, next, ordinary, book)

def same_book(+reuse: Bool, +w: Nat, +s: Layout.Layout, +cache: B.Stock, +book: B.Book) ->
    {build(False{}, w, s, cache, book) == build(reuse, w, s, cache, book) : B.Book}:
  match reuse:
    case False{}: {==}
    case True{}:
      +g = Cached.graph(Cached.always(), w, Addr.one(), Addr.zero(), w, s, 64, cache)
      +eps = Layout.ep_targets(s)
      +id = Layout.slice_id(s)
      %Stream.same_layers(99n, 1n, w, s, cache) :
        {planes(eps, id, w, s, cache, _, Stream.layers(100n, 0n, w, s, cache), book) == build(True{}, w, s, cache, book) : B.Book}
      %Stream.same_layers(100n, 0n, w, s, cache) :
        {planes(eps, id, w, s, cache, Cached.layers(99n, 1n, g), _, book) == build(True{}, w, s, cache, book) : B.Book}
      Equal.cong(T.Table, B.Book, +v => planes(eps, id, w, s, cache, v, Cached.sweep(0n, v, g), book),
        Cached.layers(99n, 1n, g), Profiles.layers(99n, 1n, g),
        Equal.sym(T.Table, Profiles.layers(99n, 1n, g), Cached.layers(99n, 1n, g), Profiles.equivalent(99n, 1n, g)))

# Thirteen address bits cover the kings and turn. One mobile officer adds six.
def reuse_graph(width: Nat) -> Bool: Nat.is_le(width, 19n)

def generate(+w: Nat, +s: Layout.Layout, cache: B.Stock, book: B.Book) -> B.Book:
  build(reuse_graph(w), w, s, cache, book)

def generated(+w: Nat, +s: Layout.Layout, +cache: B.Stock, +book: B.Book, +sound: B.Sound(cache), good: B.Good(book)) ->
    B.Good(generate(w, s, cache, book)):
  %same_book(reuse_graph(w), w, s, cache, book) : B.Good(_)
  +next = Stream.layers(99n, 1n, w, s, cache)
  +one = Stream.iterated(99n, 1n, w, s, cache, {==}, sound)
  zero = Stream.swept(w, Addr.one(), Addr.zero(), w, s, 64, cache, 0n, next, {==}, one, sound)
  planes_good(Layout.ep_targets(s), Layout.slice_id(s), w, s, cache, next, Stream.layers(100n, 0n, w, s, cache), book, sound, one, zero, good)
