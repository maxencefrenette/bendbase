import Base
import ../laws/laws.bend as L
import ../laws/move_rules.bend as C
import ./pawn_index.bend as I
import ./table_layout.bend as Plane
import ./castling.bend as Castle
import ./pawn_cache.bend as B
import ./table_slice.bend as Slice
import ./pawn_schedule.bend as Plan
import ./pawn_value.bend as V
import ./four_man_material.bend as A
import ./four_man_index.bend as FourI
import ./four_man_table.bend as Four
import ./three_man_index.bend as Index
import ./three_man_layers.bend as Three
import ./capture_tables.bend as Lower

def slice(+castling: Bool, w: Nat, s: I.Layout, cache: B.Stock, book: B.Book) -> B.Book:
  Slice.generate(w, Plane.Layout{castling, Plane.FixedPawns{s}}, cache, book)

def slice_good(+castling: Bool, +w: Nat, +s: I.Layout, +cache: B.Stock, +book: B.Book, sound: B.Sound(cache), good: B.Good(book)) ->
    B.Good(slice(castling, w, s, cache, book)):
  Slice.generated(w, Plane.Layout{castling, Plane.FixedPawns{s}}, cache, book, sound, good)

def fill(+castling: Bool, xs: List<&2, I.Layout>, +width: Nat, +lower: B.Book, +current: B.Book) -> B.Book:
  match xs:
    case Nil{}: current
    case +s <> rest:
      fill(castling, rest, width, lower, slice(castling, Nat.min(width, Castle.width(castling, I.width(s))), s, B.Stock{lower, current}, current))

def filled(+castling: Bool, +xs: List<&2, I.Layout>, +width: Nat, +lower: B.Book, +current: B.Book, +base: B.Good(lower), +good: B.Good(current)) ->
    B.Good(fill(castling, xs, width, lower, current)):
  match xs:
    case Nil{}: good
    case +s <> +rest:
      +w = Nat.min(width, Castle.width(castling, I.width(s)))
      +cache = {B.Stock{lower, current} : B.Stock}
      filled(castling, rest, width, lower, slice(castling, w, s, cache, current), base, slice_good(castling, w, s, cache, current, (base, good), good))

def singles(xs: List<&2, A.Piece>, +w: Nat, b: B.Book) -> B.Book:
  match xs:
    case Nil{}: b
    case +x <> tail:
      t = Lower.table(w, Index.kind_prefix(A.kind(x)))
      singles(tail, w, B.insert(24n, B.single_key(x), B.Single{t}, b))

def singles_good(+xs: List<&2, A.Piece>, +w: Nat, +b: B.Book, good: B.Good(b)) -> B.Good(singles(xs, w, b)):
  match xs:
    case Nil{}: good
    case +x <> +tail:
      +k = Index.kind_prefix(A.kind(x))
      +e = {B.Single{Lower.table(w, k)} : B.Entry}
      singles_good(tail, w, B.insert(24n, B.single_key(x), e, b), B.inserted(24n, B.single_key(x), e, b, Three.generated(w, 100n, 0n, k), good))

def single(m: Maybe<&2, B.Entry>) -> Three.Table:
  match m:
    case Some{B.Single{t}}: t
    case _: Three.EmptyTable{}

def single_good(+m: Maybe<&2, B.Entry>, good: B.Found(m)) -> Three.Valid(100n, 0n, single(m)):
  match m:
    case None{}: Unit{}
    case Some{B.Single{t}}: good
    case Some{B.Slice{_, _, _, _}}: Unit{}
    case Some{B.Pair{_, _, _}}: Unit{}

def lower(+b: B.Book, +x: A.Piece, +y: A.Piece) -> Lower.Cache:
  Lower.Double{Index.kind_prefix(A.kind(x)), single(B.find(b, B.single_key(x))), single(B.find(b, B.single_key(y)))}

def lower_good(+b: B.Book, +x: A.Piece, +y: A.Piece, +good: B.Good(b)) -> Lower.Good(lower(b, x, y)):
  (single_good(B.find(b, B.single_key(x)), B.found(b, B.single_key(x), good)), single_good(B.find(b, B.single_key(y)), B.found(b, B.single_key(y), good)))

def capture(b: B.Book, pair: A.Pairing) -> Lower.Cache:
  match pair:
    case A.Together{x, y}: lower(b, x, y)
    case A.Apart{x, y}: lower(b, x, y)

def capture_good(+b: B.Book, +pair: A.Pairing, good: B.Good(b)) -> Lower.Good(capture(b, pair)):
  match pair:
    case A.Together{+x, +y}: lower_good(b, x, y, good)
    case A.Apart{+x, +y}: lower_good(b, x, y, good)

def pairs(xs: List<&2, A.Pairing>, +w: Nat, +base: B.Book, b: B.Book) -> B.Book:
  match xs:
    case Nil{}: b
    case +p <> tail:
      t = Four.build(w, p, capture(base, p), FourI.equal_split(p))
      pairs(tail, w, base, B.insert(24n, B.pair_key(p), B.Pair{w, p, t}, b))

def pairs_good(+xs: List<&2, A.Pairing>, +w: Nat, +base: B.Book, +b: B.Book, +valid: B.Good(base), good: B.Good(b)) -> B.Good(pairs(xs, w, base, b)):
  match xs:
    case Nil{}: good
    case +p <> +tail:
      +cache = capture(base, p)
      +same = FourI.equal_split(p)
      +e = {B.Pair{w, p, Four.build(w, p, cache, same)} : B.Entry}
      pairs_good(tail, w, base, B.insert(24n, B.pair_key(p), e, b), valid,
        B.inserted(24n, B.pair_key(p), e, b, Four.built(w, p, cache, same, capture_good(base, p, valid)), good))

def groups(+castling: Bool, xs: List<&2, Plan.Group>, +w: Nat, b: B.Book) -> B.Book:
  match xs:
    case Nil{}: b
    case g <> rest: groups(castling, rest, w, fill(castling, Plan.layouts(g), w, B.Empty{}, b))

def groups_good(+castling: Bool, +xs: List<&2, Plan.Group>, +w: Nat, +b: B.Book, good: B.Good(b)) -> B.Good(groups(castling, xs, w, b)):
  match xs:
    case Nil{}: good
    case +g <> +rest:
      +ls = Plan.layouts(g)
      groups_good(castling, rest, w, fill(castling, ls, w, B.Empty{}, b), filled(castling, ls, w, B.Empty{}, b, Unit{}, good))

def generate(+castling: Bool, +width: Nat, four_width: Nat, three_width: Nat, +p: A.PawnEnding) -> B.Book:
  +g = Plan.group(p)
  +base = singles(Plan.officers(), three_width, B.Empty{})
  promoted = pairs(Plan.promotions(g), four_width, base, base)
  lower_tables = groups(castling, Plan.dependencies(g), width, promoted)
  fill(castling, Plan.layouts(g), width, lower_tables, B.Empty{})

def generated(+castling: Bool, +width: Nat, +four_width: Nat, +three_width: Nat, +p: A.PawnEnding) -> B.Good(generate(castling, width, four_width, three_width, p)):
  +g = Plan.group(p)
  +base = singles(Plan.officers(), three_width, B.Empty{})
  +bg = singles_good(Plan.officers(), three_width, B.Empty{}, Unit{})
  +promoted = pairs(Plan.promotions(g), four_width, base, base)
  pg = pairs_good(Plan.promotions(g), four_width, base, base, bg, bg)
  +deps = Plan.dependencies(g)
  +lower_tables = groups(castling, deps, width, promoted)
  filled(castling, Plan.layouts(g), width, lower_tables, B.Empty{}, groups_good(castling, deps, width, promoted, pg), Unit{})

def belongs(pair: A.PawnEnding, p: C.Position) -> Bool:
  Four.matches(A.pawn_material(pair), Four.admissible, p)

def member(+pair: A.PawnEnding, +p: C.Position, root: A.Playable(A.pawn_material(pair), p)) -> {belongs(pair, p) == True{} : Bool}:
  Four.class_member(A.pawn_material(pair), p, root)

def score(b: B.Book, +p: C.Position, h: Nat) -> L.WDL:
  match h:
    case 0n: B.from_entry(B.find(b, B.key(p)), p, u => V.value(p))
    case 1n+_: V.value(p)

def score_correct(+b: B.Book, +p: C.Position, +h: Nat, eq: {C.clock(p) == h : Nat}, good: B.Good(b)) -> {score(b, p, h) == V.value(p) : L.WDL}:
  match h:
    case 0n: B.entry_correct(B.find(b, B.key(p)), p, u => V.value(p), eq, B.found(b, B.key(p), good), {==})
    case 1n+_: {==}

def answer(inside: Bool, b: B.Book, +p: C.Position) -> Maybe<L.WDL>:
  match inside:
    case False{}: None{}
    case True{}: Some{score(b, p, C.clock(p))}

def probe(+pair: A.PawnEnding, b: B.Book, +p: C.Position) -> Maybe<L.WDL>:
  answer(belongs(pair, p), b, p)

def valid_probe(+pair: A.PawnEnding, +b: B.Book, +p: C.Position, root: A.Playable(A.pawn_material(pair), p), good: B.Good(b)) ->
    {probe(pair, b, p) == Some{V.value(p)} : Maybe<L.WDL>}:
  %Equal.sym(Bool, belongs(pair, p), True{}, member(pair, p, root)) : {answer(_, b, p) == Some{V.value(p)} : Maybe<L.WDL>}
  Equal.cong(L.WDL, Maybe<L.WDL>, v => Some{v}, score(b, p, C.clock(p)), V.value(p), score_correct(b, p, C.clock(p), {==}, good))

def correct(+castling: Bool, +w: Nat, +four: Nat, +three: Nat, +pair: A.PawnEnding, +p: C.Position, root: A.Playable(A.pawn_material(pair), p)) ->
    {probe(pair, generate(castling, w, four, three, pair), p) == Some{V.value(p)} : Maybe<L.WDL>}:
  valid_probe(pair, generate(castling, w, four, three, pair), p, root, generated(castling, w, four, three, pair))
