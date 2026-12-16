import Base
import ./wave_pawn_table.bend as Pages
import ./wave_pair_table.bend as Wave
import ./wdl_trie.bend as T
import ./wave_single.bend as One
import ./officer_atlas.bend as Atlas
import ../laws/laws.bend as L
import ../laws/move_rules.bend as C
import ./pawn_index.bend as I
import ./table_layout.bend as Plane
import ./pawn_cache.bend as B
import ./table_slice.bend as Slice
import ./paired_pawn_slices.bend as Paired
import ./pawn_schedule.bend as Plan
import ./pawn_successors.bend as Next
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

type Visit is Data:
  SinglePlane{}
  BothArmies{other: I.Layout}
  AlreadyPaired{}

def half(second: Bool, +s: I.Layout) -> Visit:
  match second:
    case True{}: AlreadyPaired{}
    case False{}:
      +other = I.reflected(s)
      Bool.pick(Visit, U32.is_eq(I.id(s), I.id(other)), SinglePlane{}, Bool.pick(Visit, I.wing(s), AlreadyPaired{}, BothArmies{other}))

def plan(on: Bool, +s: I.Layout) -> Visit:
  match on s:
    case False{} _: SinglePlane{}
    case True{} _: half(I.mirrored(s), s)

def visit(paired: Paired.Mode, v: Visit, +c: Bool, w: Nat, +s: I.Layout, stock: B.Stock, b: B.Book) -> B.Book:
  match paired v:
    case Paired.Single{} _: slice(c, w, s, stock, b)
    case Paired.Shared{_} SinglePlane{}: slice(c, w, s, stock, b)
    case Paired.Shared{_} AlreadyPaired{}: b
    case Paired.Shared{moves} BothArmies{other}: Pages.generate(moves, U32.is_lt(I.file_order(s), 7), w, c, s, other, stock, b)

def visited(+paired: Paired.Mode, +v: Visit, +c: Bool, +w: Nat, +s: I.Layout, +stock: B.Stock, +b: B.Book,
            cert: Paired.Certified(paired), sound: B.Sound(stock), good: B.Good(b)) -> B.Good(visit(paired, v, c, w, s, stock, b)):
  match paired v:
    case Paired.Single{} _: slice_good(c, w, s, stock, b, sound, good)
    case Paired.Shared{_} SinglePlane{}: slice_good(c, w, s, stock, b, sound, good)
    case Paired.Shared{_} AlreadyPaired{}: good
    case Paired.Shared{+moves} BothArmies{+other}:
      (maps, valid) = cert
      Pages.generated(moves, U32.is_lt(I.file_order(s), 7), w, c, s, other, stock, b, maps, valid, sound, good)

# Complete schedules visit one member of each symmetry class at the
# same total pawn distance. Each push therefore finds both child orientations.
def walk(+paired: Paired.Mode, +c: Bool, xs: List<&2, I.Layout>, +width: Nat, +lower: B.Book, +current: B.Book) -> B.Book:
  match xs:
    case Nil{}: current
    case +s <> rest:
      +native = I.stored_width(c, s)
      +w = Nat.min(width, native)
      v = plan(Nat.is_eq(w, native) && Nat.is_le(w, 19n), s)
      walk(paired, c, rest, width, lower, visit(paired, v, c, w, s, Next.prepare(Next.keys(s), lower, current), current))

def walked(+paired: Paired.Mode, +c: Bool, +xs: List<&2, I.Layout>, +width: Nat, +lower: B.Book, +current: B.Book, +cert: Paired.Certified(paired), +base: B.Good(lower), +good: B.Good(current)) ->
    B.Good(walk(paired, c, xs, width, lower, current)):
  match xs:
    case Nil{}: good
    case +s <> +rest:
      +native = I.stored_width(c, s)
      +w = Nat.min(width, native)
      +v = plan(Nat.is_eq(w, native) && Nat.is_le(w, 19n), s)
      +stock = Next.prepare(Next.keys(s), lower, current)
      +sound = Next.prepared(Next.keys(s), lower, current, base, good)
      walked(paired, c, rest, width, lower, visit(paired, v, c, w, s, stock, current), cert, base, visited(paired, v, c, w, s, stock, current, cert, sound, good))

# Retain dependency order within each file group. The common book is
# read-only. Only newly generated entries take part in the final union.
def divide(+paired: Paired.Mode, n: Nat, +c: Bool, +xs: List<&2, I.Layout>, +w: Nat, +lower: B.Book) -> B.Book:
  match n:
    case 0n: walk(paired, c, xs, w, lower, B.Empty{})
    case 1n++j:
      +bit = U32.shln(1, j)
      l r = divide(paired, j, c, Plan.bucket(bit, 0, xs), w, lower) divide(paired, j, c, Plan.bucket(bit, bit, xs), w, lower)
      B.union(l, r)

def divided(+paired: Paired.Mode, +n: Nat, +c: Bool, +xs: List<&2, I.Layout>, +w: Nat, +lower: B.Book, +cert: Paired.Certified(paired), +base: B.Good(lower)) ->
    B.Good(divide(paired, n, c, xs, w, lower)):
  match n:
    case 0n: walked(paired, c, xs, w, lower, B.Empty{}, cert, base, Unit{})
    case 1n++j:
      +bit = U32.shln(1, j)
      +l = Plan.bucket(bit, 0, xs)
      +r = Plan.bucket(bit, bit, xs)
      B.union_good(divide(paired, j, c, l, w, lower), divide(paired, j, c, r, w, lower), divided(paired, j, c, l, w, lower, cert, base), divided(paired, j, c, r, w, lower, cert, base))

def files(n: Nat, c: Bool, +xs: List<&2, I.Layout>, +w: Nat, lower: B.Book) -> B.Book:
  divide(Paired.prepare(Paired.enabled(Paired.depth(xs)), w), n, c, xs, w, lower)

def files_good(+n: Nat, +c: Bool, +xs: List<&2, I.Layout>, +w: Nat, +lower: B.Book, +base: B.Good(lower)) ->
    B.Good(files(n, c, xs, w, lower)):
  +d = Paired.depth(xs)
  +on = Paired.enabled(d)
  divided(Paired.prepare(on, w), n, c, xs, w, lower, Paired.certified(on, d, w, {==}), base)

def collect(c: Bool, xs: List<&2, I.Layout>, w: Nat, +lower: B.Book) -> B.Book:
  B.union(files(2n, c, xs, w, lower), lower)

def collected(+c: Bool, +xs: List<&2, I.Layout>, +w: Nat, +lower: B.Book, +base: B.Good(lower)) ->
    B.Good(collect(c, xs, w, lower)):
  B.union_good(files(2n, c, xs, w, lower), lower, files_good(2n, c, xs, w, lower, base), base)

def fill(c: Bool, xs: List<&2, I.Layout>, w: Nat, lower: B.Book, current: B.Book) -> B.Book:
  walk(Paired.Single{}, c, xs, w, lower, current)

def filled(+c: Bool, +xs: List<&2, I.Layout>, +w: Nat, +lower: B.Book, +current: B.Book, base: B.Good(lower), good: B.Good(current)) ->
    B.Good(fill(c, xs, w, lower, current)):
  walked(Paired.Single{}, c, xs, w, lower, current, Unit{}, base, good)

def single_entry(+w: Nat, +x: A.Piece) -> B.Book:
  t = Lower.table(w,Index.kind_prefix(A.kind(x)))
  B.insert(24n,B.single_key(x),B.Single{t},B.Empty{})

def entry_good(+w: Nat, +x: A.Piece) -> B.Good(single_entry(w,x)):
  +k = Index.kind_prefix(A.kind(x))
  B.inserted(24n,B.single_key(x),B.Single{Lower.table(w,k)},B.Empty{},One.generated(w,k),Unit{})

def singles(xs: List<&2, A.Piece>, +w: Nat, b: B.Book) -> B.Book:
  match xs:
    case Nil{}: b
    case x <> tail:
      a c = single_entry(w,x) singles(tail,w,b)
      B.union(a,c)

def singles_good(+xs: List<&2, A.Piece>, +w: Nat, +b: B.Book, good: B.Good(b)) -> B.Good(singles(xs, w, b)):
  match xs:
    case Nil{}: good
    case +x <> +tail:
      B.union_good(single_entry(w,x),singles(tail,w,b),entry_good(w,x),singles_good(tail,w,b,good))

def single(m: Maybe<&2, B.Entry>) -> Three.Table:
  match m:
    case Some{B.Single{t}}: t
    case _: Three.EmptyTable{}

def single_good(+m: Maybe<&2, B.Entry>, good: B.Found(m)) -> Three.Valid(100n, 0n, single(m)):
  match m:
    case None{}: Unit{}
    case Some{B.Single{t}}: good
    case Some{B.Slice{_, _, _, _}}: Unit{}
    case Some{B.ReflectedSlice{_, _, _, _}}: Unit{}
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

type Results is Data:
  Empty{}
  Table{pair: A.Pairing, table: Maybe<&2,T.Table>, tail: Results}
  Both{left: Results, right: Results}

def Certified(+w: Nat, r: Results) -> Data:
  match r:
    case Empty{}: Unit
    case Table{+p,t,xs}: Sigma<&2,&2,Wave.Good(FourI.equal_split(p),w,p,t),_ => Certified(w,xs)>
    case Both{l,h}: Sigma<&2,&2,Certified(w,l),_ => Certified(w,h)>

def schedule(+help: Wave.Aid, +checks: Atlas.Checks, xs: List<&2,A.Pairing>, +w: Nat, +base: B.Book) -> Results:
  match xs:
    case Nil{}: Empty{}
    case +p <> tail:
      t = Wave.shared(checks,FourI.equal_split(p),w,p,capture(base,p),help)
      Table{p,t,schedule(help,checks,tail,w,base)}

def scheduled(+checks: Atlas.Checks, +xs: List<&2,A.Pairing>, +w: Nat, +base: B.Book, +valid: B.Good(base), +safe: Atlas.Good(w,checks)) ->
    Certified(w,schedule(Wave.prepare(w,Nat.min(w,6n)),checks,xs,w,base)):
  match xs:
    case Nil{}: Unit{}
    case +p <> +tail:
      (Wave.generated(checks,FourI.equal_split(p),w,p,capture(base,p),capture_good(base,p,valid),safe),
       scheduled(checks,tail,w,base,valid,safe))

# Split independent material classes evenly before doing any of the
# expensive generation, so that workers start on different tables.
def choose(take: Bool, x: A.Pairing, xs: List<&2,A.Pairing>) -> List<&2,A.Pairing>:
  match take:
    case False{}: xs
    case True{}: x <> xs

def alternate(xs: List<&2,A.Pairing>, +take: Bool) -> List<&2,A.Pairing>:
  match xs:
    case Nil{}: []
    # Keep consecutive pairs together so a worker can reuse its
    # full-size label array before the much smaller pawn planes start.
    case x <> Nil{}: choose(take,x,[])
    case A.Together{A.Queen{},A.Rook{}} <> rest:
      choose(take,A.Together{A.Queen{},A.Rook{}},alternate(rest,Bool.not(take)))
    case A.Apart{A.Queen{},A.Rook{}} <> rest:
      choose(take,A.Apart{A.Queen{},A.Rook{}},alternate(rest,Bool.not(take)))
    case x <> y <> tail: choose(take,x,choose(take,y,alternate(tail,Bool.not(take))))

def branches(n: Nat, +help: Wave.Aid, +checks: Atlas.Checks, +xs: List<&2,A.Pairing>, +w: Nat, +base: B.Book) -> Results:
  match n:
    case 0n: schedule(help,checks,xs,w,base)
    case 1n:
      l r = schedule(help,checks,alternate(xs,True{}),w,base) schedule(help,checks,alternate(xs,False{}),w,base)
      Both{l,r}
    case 2n++j:
      l r = branches(1n+j,help,checks,alternate(xs,True{}),w,base) branches(1n+j,help,checks,alternate(xs,False{}),w,base)
      Both{l,r}

def branched(+n: Nat, +checks: Atlas.Checks, +xs: List<&2,A.Pairing>, +w: Nat, +base: B.Book, +valid: B.Good(base), +safe: Atlas.Good(w,checks)) ->
    Certified(w,branches(n,Wave.prepare(w,Nat.min(w,6n)),checks,xs,w,base)):
  match n:
    case 0n: scheduled(checks,xs,w,base,valid,safe)
    case 1n: (scheduled(checks,alternate(xs,True{}),w,base,valid,safe),scheduled(checks,alternate(xs,False{}),w,base,valid,safe))
    case 2n++j:
      (branched(1n+j,checks,alternate(xs,True{}),w,base,valid,safe),
       branched(1n+j,checks,alternate(xs,False{}),w,base,valid,safe))

# Keep the general generator outside each parallel task. It is only
# used for a different width or a rejected proposal.
def store(r: Results, +checks: Atlas.Checks, +w: Nat, +base: B.Book, b: B.Book) -> B.Book:
  match r:
    case Empty{}: b
    case Table{+p,t,xs}:
      table = Four.compact(checks,w,p,capture(base,p),FourI.equal_split(p),t)
      B.insert(24n,B.pair_key(p),B.Pair{w,p,table},store(xs,checks,w,base,b))
    case Both{l,h}: store(l,checks,w,base,store(h,checks,w,base,b))

def stored(+r: Results, +checks: Atlas.Checks, +w: Nat, +base: B.Book, +b: B.Book, cert: Certified(w,r),
    +valid: B.Good(base), good: B.Good(b), +safe: Atlas.Good(w,checks)) -> B.Good(store(r,checks,w,base,b)):
  match r:
    case Empty{}: good
    case Table{+p,+t,+xs}:
      (yes,rest) = cert
      +cache = capture(base,p)
      +single = FourI.equal_split(p)
      +e = {B.Pair{w,p,Four.compact(checks,w,p,cache,single,t)} : B.Entry}
      B.inserted(24n,B.pair_key(p),e,store(xs,checks,w,base,b),
        Four.compacted(checks,w,p,cache,single,t,capture_good(base,p,valid),safe,yes),
        stored(xs,checks,w,base,b,rest,valid,good,safe))
    case Both{+l,+h}:
      (a,z) = cert
      stored(l,checks,w,base,store(h,checks,w,base,b),a,valid,stored(h,checks,w,base,b,z,valid,good,safe),safe)

def batch(+checks: Atlas.Checks, xs: List<&2,A.Pairing>, +w: Nat, +base: B.Book, b: B.Book) -> B.Book:
  store(branches(4n,Wave.prepare(w,Nat.min(w,6n)),checks,xs,w,base),checks,w,base,b)

def batch_good(+checks: Atlas.Checks, +xs: List<&2,A.Pairing>, +w: Nat, +base: B.Book, +b: B.Book, +valid: B.Good(base), good: B.Good(b), +safe: Atlas.Good(w,checks)) ->
    B.Good(batch(checks,xs,w,base,b)):
  stored(branches(4n,Wave.prepare(w,Nat.min(w,6n)),checks,xs,w,base),checks,w,base,b,branched(4n,checks,xs,w,base,valid,safe),valid,good,safe)

def pairs(xs: List<&2, A.Pairing>, w: Nat, base: B.Book, b: B.Book) -> B.Book:
  batch(Atlas.Local{}, xs, w, base, b)

def pairs_good(+xs: List<&2, A.Pairing>, +w: Nat, +base: B.Book, +b: B.Book, valid: B.Good(base), good: B.Good(b)) -> B.Good(pairs(xs, w, base, b)):
  batch_good(Atlas.Local{}, xs, w, base, b, valid, good, Unit{})

# Only a rook companion can retain a castling right in a fixed-pawn plane.
def group_rights(requested: Bool, g: Plan.Group) -> Bool:
  match g:
    case Plan.WithOfficer{_, A.Rook{}}: requested
    case _: False{}

def groups(+castling: Bool, xs: List<&2, Plan.Group>, +w: Nat, b: B.Book) -> B.Book:
  match xs:
    case Nil{}: b
    case +g <> rest: groups(castling, rest, w, collect(group_rights(castling, g), Plan.layouts(g), w, b))

def groups_good(+castling: Bool, +xs: List<&2, Plan.Group>, +w: Nat, +b: B.Book, good: B.Good(b)) -> B.Good(groups(castling, xs, w, b)):
  match xs:
    case Nil{}: good
    case +g <> +rest:
      +ls = Plan.layouts(g)
      +rights = group_rights(castling, g)
      groups_good(castling, rest, w, collect(rights, ls, w, b), collected(rights, ls, w, b, good))

def from_pieces(pieces: List<&2,A.Piece>, +castling: Bool, +width: Nat, four_width: Nat, three_width: Nat, +p: A.PawnEnding) -> B.Book:
  +g = Plan.group(p)
  +base = singles(pieces, three_width, B.Empty{})
  promoted = pairs(Plan.promotions(g), four_width, base, base)
  lower_tables = groups(castling, Plan.dependencies(g), width, promoted)
  files(2n, group_rights(castling, g), Plan.layouts(g), width, lower_tables)

def built_from(+pieces: List<&2,A.Piece>, +castling: Bool, +width: Nat, +four_width: Nat, +three_width: Nat, +p: A.PawnEnding) -> B.Good(from_pieces(pieces, castling, width, four_width, three_width, p)):
  +g = Plan.group(p)
  +base = singles(pieces, three_width, B.Empty{})
  +bg = singles_good(pieces, three_width, B.Empty{}, Unit{})
  +promoted = pairs(Plan.promotions(g), four_width, base, base)
  pg = pairs_good(Plan.promotions(g), four_width, base, base, bg, bg)
  +deps = Plan.dependencies(g)
  +lower_tables = groups(castling, deps, width, promoted)
  files_good(2n, group_rights(castling, g), Plan.layouts(g), width, lower_tables, groups_good(castling, deps, width, promoted, pg))

def generate(+castling: Bool, +width: Nat, four_width: Nat, three_width: Nat, +p: A.PawnEnding) -> B.Book:
  from_pieces(Plan.officers(),castling,width,four_width,three_width,p)

def generated(+castling: Bool, +width: Nat, +four_width: Nat, +three_width: Nat, +p: A.PawnEnding) ->
    B.Good(generate(castling,width,four_width,three_width,p)):
  built_from(Plan.officers(),castling,width,four_width,three_width,p)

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
