import Base
import ./table_address.bend as Addr
import ../laws/laws.bend as L
import ../laws/move_rules.bend as C
import ./pawn_index.bend as I
import ./five_man_index.bend as Grouped
import ./table_layout.bend as Plane
import ./pawn_value.bend as V
import ./four_man_graph.bend as D
import ./four_man_value.bend as F
import ./four_man_material.bend as A
import ./four_man_table.bend as Four
import ./three_man_value.bend as Three
import ./three_man_index.bend as Index
import ./three_man_layers.bend as Layers
import ./three_man_graph.bend as G
import ./material_weight.bend as W
import ./wdl_trie.bend as T

def slot(+layout: Plane.Layout, ep: U32, h: Nat, +k: Addr.Key) -> L.WDL:
  D.stored(Plane.enabled(layout, k), u => V.value(Plane.position(layout, k, ep, h)))

def Valid(width: Nat, +layout: Plane.Layout, +ep: U32, +h: Nat, t: T.Table) -> Data:
  T.Good(slot(layout, ep, h), width, Addr.one(), Addr.zero(), t)

def active(+layout: Plane.Layout, +ep: U32, +h: Nat, +k: Addr.Key, yes: {Plane.enabled(layout, k) == True{} : Bool}) ->
    {slot(layout, ep, h, k) == V.value(Plane.position(layout, k, ep, h)) : L.WDL}:
  %Equal.sym(Bool, Plane.enabled(layout, k), True{}, yes) : {D.stored(_, u => V.value(Plane.position(layout, k, ep, h))) == V.value(Plane.position(layout, k, ep, h)) : L.WDL}
  {==}

def hit(+w: Nat, +s: Plane.Layout, +ep: U32, +t: T.Table, +p: C.Position, +k: Addr.Key, on: Bool,
        same: Maybe<&2, {p == Plane.position(s, T.address(w, Addr.one(), Addr.zero(), k), ep, 0n) : C.Position}>) -> L.WDL:
  match on same:
    case True{} Some{_}: T.read(t, k)
    case _ _: V.value(p)

def hit_correct(+w: Nat, +s: Plane.Layout, +ep: U32, +t: T.Table, +p: C.Position, +k: Addr.Key, +on: Bool,
    +same: Maybe<&2, {p == Plane.position(s, T.address(w, Addr.one(), Addr.zero(), k), ep, 0n) : C.Position}>,
    yes: {Plane.enabled(s, T.address(w, Addr.one(), Addr.zero(), k)) == on : Bool}, valid: Valid(w, s, ep, 0n, t)) ->
    {hit(w, s, ep, t, p, k, on, same) == V.value(p) : L.WDL}:
  match on same:
    case True{} Some{eq}:
      +a = T.address(w, Addr.one(), Addr.zero(), k)
      %Equal.sym(C.Position, p, Plane.position(s, a, ep, 0n), eq) : {T.read(t, k) == V.value(_) : L.WDL}
      Equal.trans(L.WDL, T.read(t, k), slot(s, ep, 0n, a), V.value(Plane.position(s, a, ep, 0n)),
        T.correct(slot(s, ep, 0n), w, Addr.one(), Addr.zero(), t, k, valid), active(s, ep, 0n, a, yes))
    case True{} None{}: {==}
    case False{} _: {==}

def read_plane(+w: Nat, +s: Plane.Layout, +ep: U32, t: T.Table, +p: C.Position) -> L.WDL:
  +k = Plane.key(s, p)
  +a = T.address(w, Addr.one(), Addr.zero(), k)
  +decoded = Plane.position(s, a, ep, 0n)
  hit(w, s, ep, t, p, k, Plane.usable(s, a, decoded), Index.same(p, decoded))

def plane_correct(+w: Nat, +s: Plane.Layout, +ep: U32, +t: T.Table, +p: C.Position, good: Valid(w, s, ep, 0n, t)) ->
    {read_plane(w, s, ep, t, p) == V.value(p) : L.WDL}:
  +k = Plane.key(s, p)
  +a = T.address(w, Addr.one(), Addr.zero(), k)
  hit_correct(w, s, ep, t, p, k, Plane.enabled(s, a), Index.same(p, Plane.position(s, a, ep, 0n)), {==}, good)

# The directory contains fixed-pawn slices and the pawnless promotion tables.
type Entry is Data:
  Slice{width: Nat, layout: Plane.Layout, ep: U32, table: T.Table}
  Single{table: Layers.Table}
  Pair{width: Nat, pair: A.Pairing, tables: Four.Tables}

def ValidEntry(e: Entry) -> Data:
  match e:
    case Slice{w, s, ep, t}: Valid(w, s, ep, 0n, t)
    case Single{t}: Layers.Valid(100n, 0n, t)
    case Pair{w, a, t}: Four.Good(w, a, t)

def single(+p: C.Position, t: Layers.Table, weight: Nat) -> L.WDL:
  match weight:
    case 1n+0n: Layers.cached(100n, 0n, t, p)
    case _: V.value(p)

def pair_score(+w: Nat, +a: A.Pairing, t: Four.Tables, +p: C.Position, small: Bool) -> L.WDL:
  match small:
    case True{}: Four.score(w, a, t, C.clock(p), p)
    case False{}: V.value(p)

def read(entry: Entry, +p: C.Position) -> L.WDL:
  match entry:
    case Slice{w, s, ep, t}: read_plane(w, s, ep, t, p)
    case Single{t}: single(p, t, W.pieces(p))
    case Pair{+w, +a, t}: pair_score(w, a, t, p, V.legacy(W.pieces(p)))

def one(+n: Nat, eq: {n == 1n : Nat}) -> W.Le(n, 1n):
  W.lower(1n, n, 1n, Equal.sym(Nat, n, 1n, eq), Unit{})

def single_correct(+p: C.Position, +t: Layers.Table, +weight: Nat, eq: {W.pieces(p) == weight : Nat}, zero: {C.clock(p) == 0n : Nat}, good: Layers.Valid(100n, 0n, t)) ->
    {single(p, t, weight) == V.value(p) : L.WDL}:
  match weight:
    case 0n: {==}
    case 1n+0n:
      +room = one(W.pieces(p), eq)
      %Equal.sym(L.WDL, V.value(p), F.value(p), V.old_score(p, V.old(W.pieces(p), W.weaken(W.pieces(p), 1n, room)))) : {Layers.cached(100n, 0n, t, p) == _ : L.WDL}
      %Equal.sym(L.WDL, F.value(p), Three.value(p), F.reduced(Nat.sub(100n, C.clock(p)), p, room)) : {Layers.cached(100n, 0n, t, p) == _ : L.WDL}
      %Equal.sym(Nat, C.clock(p), 0n, zero) : {Layers.cached(100n, 0n, t, p) == Three.at_depth(Nat.sub(100n, _), p) : L.WDL}
      Layers.correct(100n, 0n, t, p, good)
    case 2n+_: {==}

def pair_correct(+w: Nat, +a: A.Pairing, +t: Four.Tables, +p: C.Position, +small: Bool,
                 eq: {V.legacy(W.pieces(p)) == small : Bool}, good: Four.Good(w, a, t)) ->
    {pair_score(w, a, t, p, small) == V.value(p) : L.WDL}:
  match small:
    case False{}: {==}
    case True{}:
      %Equal.sym(L.WDL, V.value(p), F.value(p), V.old_score(p, eq)) : {Four.score(w, a, t, C.clock(p), p) == _ : L.WDL}
      Four.score_correct(w, a, t, C.clock(p), p, {==}, good)

def read_correct(+entry: Entry, +p: C.Position, zero: {C.clock(p) == 0n : Nat}, good: ValidEntry(entry)) -> {read(entry, p) == V.value(p) : L.WDL}:
  match entry:
    case Slice{+w, +s, +ep, +t}: plane_correct(w, s, ep, t, p, good)
    case Single{+t}: single_correct(p, t, W.pieces(p), {==}, zero, good)
    case Pair{+w, +a, +t}: pair_correct(w, a, t, p, V.legacy(W.pieces(p)), {==}, good)

type Book is Data:
  Empty{}
  Leaf{entry: Entry}
  Branch{lo: Book, hi: Book}

def Good(book: Book) -> Data:
  match book:
    case Empty{}: Unit
    case Leaf{e}: ValidEntry(e)
    case Branch{l, r}: Sigma<&2, &2, Good(l), _ => Good(r)>

# Tables built independently have disjoint directory keys.
def union(a: Book, b: Book) -> Book:
  match a b:
    case Empty{} b: b
    case a Empty{}: a
    case Branch{l, r} Branch{x, y}: Branch{union(l, x), union(r, y)}
    case a _: a

def union_good(+a: Book, +b: Book, ga: Good(a), gb: Good(b)) -> Good(union(a, b)):
  match a b:
    case Empty{} Empty{}: Unit{}
    case Empty{} Leaf{_}: gb
    case Empty{} Branch{_, _}: gb
    case Leaf{_} Empty{}: ga
    case Branch{_, _} Empty{}: ga
    case Branch{+l, +r} Branch{+x, +y}:
      (gl, gr) = ga
      (gx, gy) = gb
      (union_good(l, x, gl, gx), union_good(r, y, gr, gy))
    case Leaf{_} Leaf{_}: ga
    case Leaf{_} Branch{_, _}: ga
    case Branch{_, _} Leaf{_}: ga

def branch(high: Bool, b: Book) -> Book:
  match high b:
    case False{} Branch{l, _}: l
    case True{} Branch{_, r}: r
    case _ _: Empty{}

def branch_good(+high: Bool, +b: Book, good: Good(b)) -> Good(branch(high, b)):
  match high b:
    case False{} Branch{l, r}:
      (x, _) = good
      x
    case True{} Branch{l, r}:
      (_, y) = good
      y
    case _ Empty{}: Unit{}
    case _ Leaf{_}: Unit{}

def link(high: Bool, changed: Book, other: Book) -> Book:
  match high:
    case False{}: Branch{changed, other}
    case True{}: Branch{other, changed}

def linked(+high: Bool, +changed: Book, +other: Book, a: Good(changed), b: Good(other)) -> Good(link(high, changed, other)):
  match high:
    case False{}: (a, b)
    case True{}: (b, a)

def insert(n: Nat, +k: Addr.Key, e: Entry, +b: Book) -> Book:
  match n:
    case 0n: Leaf{e}
    case 1n+d:
      +high = Addr.odd(k)
      link(high, insert(d, Addr.half(k), e, branch(high, b)), branch(Bool.not(high), b))

def inserted(+n: Nat, +k: Addr.Key, +e: Entry, +b: Book, valid: ValidEntry(e), +good: Good(b)) -> Good(insert(n, k, e, b)):
  match n:
    case 0n: valid
    case 1n++d:
      +high = Addr.odd(k)
      linked(high, insert(d, Addr.half(k), e, branch(high, b)), branch(Bool.not(high), b),
        inserted(d, Addr.half(k), e, branch(high, b), valid, branch_good(high, b, good)), branch_good(Bool.not(high), b, good))

def find_side(high: Bool, left: Unit -> Maybe<&2, Entry>, right: Unit -> Maybe<&2, Entry>) -> Maybe<&2, Entry>:
  match high:
    case False{}: left(Unit{})
    case True{}: right(Unit{})

def find(b: Book, +k: Addr.Key) -> Maybe<&2, Entry>:
  match b:
    case Empty{}: None{}
    case Leaf{e}: Some{e}
    case Branch{l, r}: find_side(Addr.odd(k), x => find(l, Addr.half(k)), x => find(r, Addr.half(k)))

def Found(m: Maybe<&2, Entry>) -> Data:
  match m:
    case Some{e}: ValidEntry(e)
    case None{}: Unit

def found_side(+high: Bool, left: Unit -> Maybe<&2, Entry>, right: Unit -> Maybe<&2, Entry>,
               a: Found(left(Unit{})), b: Found(right(Unit{}))) -> Found(find_side(high, left, right)):
  match high:
    case False{}: a
    case True{}: b

def found(+b: Book, +k: Addr.Key, good: Good(b)) -> Found(find(b, k)):
  match b:
    case Empty{}: Unit{}
    case Leaf{e}: good
    case Branch{+l, +r}:
      (a, c) = good
      found_side(Addr.odd(k), x => find(l, Addr.half(k)), x => find(r, Addr.half(k)), found(l, Addr.half(k), a), found(r, Addr.half(k), c))

# Keep the layout bits and select the ordinary en passant value at each leaf.
def leaf(m: Maybe<&2, Entry>) -> Book:
  match m:
    case None{}: Empty{}
    case Some{e}: Leaf{e}

def leaf_good(+m: Maybe<&2, Entry>, good: Found(m)) -> Good(leaf(m)):
  match m:
    case None{}: Unit{}
    case Some{e}: good

def roots(n: Nat, b: Book) -> Book:
  match n b:
    case 0n b: leaf(find(b, Addr.small(64)))
    case 1n+_ Empty{}: Empty{}
    case 1n+_ Leaf{e}: Leaf{e}
    case 1n++d Branch{l, r}: Branch{roots(d, l), roots(d, r)}

def roots_good(+n: Nat, +b: Book, good: Good(b)) -> Good(roots(n, b)):
  match n b:
    case 0n +b: leaf_good(find(b, Addr.small(64)), found(b, Addr.small(64), good))
    case 1n+_ Empty{}: Unit{}
    case 1n+_ Leaf{e}: good
    case 1n++d Branch{+l, +r}:
      (lg, rg) = good
      (roots_good(d, l, lg), roots_good(d, r, rg))

def slice_key(s: I.Layout, ep: U32) -> Addr.Key:
  Addr.small(U32.or(I.id(s), U32.shln(ep, 16n)))

def pair_key(a: A.Pairing) -> Addr.Key:
  match a:
    case A.Together{x, y}: Addr.small(U32.or(8388624, U32.or(U32.shln(A.piece_id(x), 2n), A.piece_id(y))))
    case A.Apart{x, y}: Addr.small(U32.or(8388640, U32.or(U32.shln(A.piece_id(x), 2n), A.piece_id(y))))

def single_key(x: A.Piece) -> Addr.Key:
  Addr.small(U32.or(8388608, A.piece_id(x)))

def men_key(m: I.Men, ep: U32) -> Addr.Key:
  match m:
    case I.One{w, s, C.Pawn{}}: slice_key(I.Solo{w, s}, ep)
    case I.One{_, _, k}: single_key(A.officer(k))
    case I.Two{w, s, C.Pawn{}, v, d, C.Pawn{}}: slice_key(I.ordered(w, s, v, d), ep)
    case I.Two{w, s, C.Pawn{}, v, _, k}: slice_key(I.WithPiece{w, s, v, A.officer(k)}, ep)
    case I.Two{w, _, k, v, d, C.Pawn{}}: slice_key(I.WithPiece{v, d, w, A.officer(k)}, ep)
    case I.Two{w, _, k, v, _, j}: pair_key(A.pairing(Bool.not(Bool.xor(w, v)), A.officer(k), A.officer(j)))
    case I.Grouped{xs}: Grouped.plane_key(Grouped.slice_id(xs), ep)
    case I.Empty{}: Addr.small(16777215)

def key(p: C.Position) -> Addr.Key:
  match p:
    case C.Pos{b, _, _, ep, _}: men_key(I.men(b, 0), ep)

def from_entry(m: Maybe<&2, Entry>, +p: C.Position, miss: Unit -> L.WDL) -> L.WDL:
  match m:
    case Some{e}: read(e, p)
    case None{}: miss(Unit{})

def entry_correct(+m: Maybe<&2, Entry>, +p: C.Position, miss: Unit -> L.WDL, zero: {C.clock(p) == 0n : Nat}, good: Found(m), exact: {miss(Unit{}) == V.value(p) : L.WDL}) ->
    {from_entry(m, p, miss) == V.value(p) : L.WDL}:
  match m:
    case Some{+e}: read_correct(e, p, zero, good)
    case None{}: exact

def lookup(current: Book, lower: Book, +k: Addr.Key, +p: C.Position) -> L.WDL:
  from_entry(find(current, k), p, u => from_entry(find(lower, k), p, v => V.value(p)))

def correct(+current: Book, +lower: Book, +k: Addr.Key, +p: C.Position, +zero: {C.clock(p) == 0n : Nat}, a: Good(current), b: Good(lower)) ->
    {lookup(current, lower, k, p) == V.value(p) : L.WDL}:
  entry_correct(find(current, k), p, u => from_entry(find(lower, k), p, v => V.value(p)), zero, found(current, k, a),
    entry_correct(find(lower, k), p, v => V.value(p), zero, found(lower, k, b), {==}))

type Stock is Data:
  Stock{lower: Book, current: Book}

def Sound(c: Stock) -> Data:
  match c:
    case Stock{l, a}: Sigma<&2, &2, Good(l), _ => Good(a)>

def reset(c: Stock, p: C.Position) -> L.WDL:
  match c:
    case Stock{l, a}:
      +q = G.clocked(p, 0n)
      lookup(a, l, key(q), q)

def reset_correct(+c: Stock, +p: C.Position, good: Sound(c)) -> {reset(c, p) == V.value(G.clocked(p, 0n)) : L.WDL}:
  match c:
    case Stock{+l, +a}:
      (lg, ag) = good
      +q = G.clocked(p, 0n)
      correct(a, l, key(q), q, G.time(p, 0n), ag, lg)
