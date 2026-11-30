import Base
import ../laws/laws.bend as L
import ./material_class.bend as M
import ../laws/move_rules.bend as C
import ./five_man_index.bend as I
import ./five_man_schedule.bend as Plan
import ./four_man_material.bend as A
import ./four_man_table.bend as Four
import ./material_family.bend as Family
import ./pawn_cache.bend as B
import ./pawn_schedule.bend as Small
import ./pawn_table.bend as Lower
import ./pawn_value.bend as V
import ./table_layout.bend as Layout
import ./castling.bend as Castle
import ./table_slice.bend as Slice

def targets(ps: I.Pawns) -> List<&2, U32>: Layout.pawn_targets(ps, [64])

def slice(+castling: Bool, w: Nat, gs: I.Groups, ps: I.Pawns, cache: B.Stock, book: B.Book) -> B.Book:
  Slice.generate(w, Layout.Layout{castling, Layout.Grouped{gs, ps}}, cache, book)

def slice_good(+castling: Bool, +w: Nat, +gs: I.Groups, +ps: I.Pawns, +cache: B.Stock, +book: B.Book, sound: B.Sound(cache), good: B.Good(book)) ->
    B.Good(slice(castling, w, gs, ps, cache, book)):
  Slice.generated(w, Layout.Layout{castling, Layout.Grouped{gs, ps}}, cache, book, sound, good)

type Builder is Data:
  Builder{castling: Bool, width: Nat, groups: I.Groups, lower: B.Book}

def store_slice(ctx: Builder, ps: I.Pawns, current: B.Book) -> B.Book:
  match ctx:
    case Builder{castling, w, gs, lower}:
      +b = {current : B.Book}
      slice(castling, w, gs, ps, B.Stock{lower, b}, b)

def fill(+ws: List<&2, Bool>, options: Plan.Choices, placed: I.Pawns, ctx: Builder, current: B.Book) -> B.Book:
  Plan.walk(~B.Book, ~Builder, ~store_slice, ws, options, placed, ctx, current)

def filled(+castling: Bool, +ws: List<&2, Bool>, +options: Plan.Choices, +placed: I.Pawns, +w: Nat, +gs: I.Groups,
           +lower: B.Book, +current: B.Book, +base: B.Good(lower), +good: B.Good(current)) ->
    B.Good(fill(ws, options, placed, Builder{castling, w, gs, lower}, current)):
  match ws:
    case Nil{}: slice_good(castling, w, gs, placed, B.Stock{lower, current}, current, (base, good), good)
    case +color <> +rest:
      match options:
        case Nil{}: good
        case Plan.Pick{+id, +left} <> +tail:
          +next = {id <> placed : I.Pawns}
          +opts = Plan.choices(rest, left, next)
          updated = fill(rest, opts, next, Builder{castling, w, gs, lower}, current)
          valid = filled(castling, rest, opts, next, w, gs, lower, current, base, good)
          filled(castling, color <> rest, tail, placed, w, gs, lower, updated, base, valid)

def distances(n: Nat, +total: Nat, +ws: List<&2, Bool>, +ctx: Builder, current: B.Book) -> B.Book:
  match n:
    case 0n: current
    case 1n+j: distances(j, 1n+total, ws, ctx, fill(ws, Plan.choices(ws, total, []), [], ctx, current))

def distances_good(+castling: Bool, +n: Nat, +total: Nat, +ws: List<&2, Bool>, +w: Nat, +gs: I.Groups, +lower: B.Book, +current: B.Book,
                   +base: B.Good(lower), good: B.Good(current)) -> B.Good(distances(n, total, ws, Builder{castling, w, gs, lower}, current)):
  match n:
    case 0n: good
    case 1n++j:
      +options = Plan.choices(ws, total, [])
      distances_good(castling, j, 1n+total, ws, w, gs, lower, fill(ws, options, [], Builder{castling, w, gs, lower}, current), base,
        filled(castling, ws, options, [], w, gs, lower, current, base, good))

def side(+castling: Bool, limit: Nat, +c: M.Class, +first_white: Bool, lower: B.Book) -> B.Book:
  +gs = I.groups(c, first_white)
  +n = Plan.pawns(c)
  distances(Plan.distance_count(n), n, Plan.colors(c, first_white), Builder{castling, Nat.min(limit, Castle.width(castling, I.width(gs))), gs, lower}, B.Empty{})

def side_good(+castling: Bool, +limit: Nat, +c: M.Class, +first_white: Bool, +lower: B.Book, good: B.Good(lower)) -> B.Good(side(castling, limit, c, first_white, lower)):
  +gs = I.groups(c, first_white)
  +n = Plan.pawns(c)
  distances_good(castling, Plan.distance_count(n), n, Plan.colors(c, first_white), Nat.min(limit, Castle.width(castling, I.width(gs))), gs, lower, B.Empty{}, good, Unit{})

def symmetric(c: M.Class) -> Bool:
  match c:
    case M.Versus{a, b}: Cmp.is_eq(M.order(a, b))

def orientations(+castling: Bool, same: Bool, +limit: Nat, +c: M.Class, +lower: B.Book) -> B.Book:
  match same:
    case True{}: side(castling, limit, c, True{}, lower)
    case False{}:
      white black = side(castling, limit, c, True{}, lower) side(castling, limit, c, False{}, lower)
      B.union(white, black)

def orientations_good(+castling: Bool, +same: Bool, +limit: Nat, +c: M.Class, +lower: B.Book, +good: B.Good(lower)) -> B.Good(orientations(castling, same, limit, c, lower)):
  match same:
    case True{}: side_good(castling, limit, c, True{}, lower, good)
    case False{}: B.union_good(side(castling, limit, c, True{}, lower), side(castling, limit, c, False{}, lower),
      side_good(castling, limit, c, True{}, lower, good), side_good(castling, limit, c, False{}, lower, good))

def build(+castling: Bool, limit: Nat, +c: M.Class, lower: B.Book) -> B.Book:
  orientations(castling, symmetric(c), limit, c, lower)

def built(+castling: Bool, +limit: Nat, +c: M.Class, +lower: B.Book, good: B.Good(lower)) -> B.Good(build(castling, limit, c, lower)):
  orientations_good(castling, symmetric(c), limit, c, lower, good)

def smaller(+castling: Bool, f: A.Family, four: Nat, three: Nat, +b: B.Book) -> B.Book:
  match f:
    case A.Kings{}: b
    case A.Three{x}: Lower.singles([x], three, b)
    case A.Four{pair}: Lower.pairs([pair], four, b, b)
    case A.Pawns{pair}: Lower.fill(castling, Small.layouts(Small.group(pair)), four, B.Empty{}, b)

def smaller_good(+castling: Bool, +f: A.Family, +four: Nat, +three: Nat, +b: B.Book, +good: B.Good(b)) -> B.Good(smaller(castling, f, four, three, b)):
  match f:
    case A.Kings{}: good
    case A.Three{+x}: Lower.singles_good([x], three, b, good)
    case A.Four{+pair}: Lower.pairs_good([pair], four, b, b, good, good)
    case A.Pawns{+pair}: Lower.filled(castling, Small.layouts(Small.group(pair)), four, B.Empty{}, b, Unit{}, good)

def dependency(+castling: Bool, small: Bool, limit: Nat, four: Nat, three: Nat, c: M.Class, +b: B.Book) -> B.Book:
  match small:
    case True{}: smaller(castling, Family.family(c), four, three, b)
    case False{}: B.union(build(castling, limit, c, b), b)

def dependency_good(+castling: Bool, +small: Bool, +limit: Nat, +four: Nat, +three: Nat, +c: M.Class, +b: B.Book, +good: B.Good(b)) ->
    B.Good(dependency(castling, small, limit, four, three, c, b)):
  match small:
    case True{}: smaller_good(castling, Family.family(c), four, three, b, good)
    case False{}: B.union_good(build(castling, limit, c, b), b, built(castling, limit, c, b, good), good)

def prepare(+castling: Bool, cs: Plan.Classes, +limit: Nat, +four: Nat, +three: Nat, b: B.Book) -> B.Book:
  match cs:
    case Nil{}: b
    case +c <> rest: prepare(castling, rest, limit, four, three, dependency(castling, Family.small_size(M.piece_count(c)), limit, four, three, c, b))

def prepared(+castling: Bool, +cs: Plan.Classes, +limit: Nat, +four: Nat, +three: Nat, +b: B.Book, good: B.Good(b)) ->
    B.Good(prepare(castling, cs, limit, four, three, b)):
  match cs:
    case Nil{}: good
    case +c <> +rest:
      +small = Family.small_size(M.piece_count(c))
      prepared(castling, rest, limit, four, three, dependency(castling, small, limit, four, three, c, b), dependency_good(castling, small, limit, four, three, c, b, good))

def generate(+castling: Bool, +limit: Nat, four: Nat, three: Nat, +material: M.Class) -> B.Book:
  build(castling, limit, material, prepare(castling, Plan.dependencies(material), limit, four, three, B.Empty{}))

def generated(+castling: Bool, +limit: Nat, +four: Nat, +three: Nat, +material: M.Class) -> B.Good(generate(castling, limit, four, three, material)):
  +cs = Plan.dependencies(material)
  built(castling, limit, material, prepare(castling, cs, limit, four, three, B.Empty{}), prepared(castling, cs, limit, four, three, B.Empty{}, Unit{}))

def probe(material: M.Class, t: B.Book, +p: C.Position) -> Maybe<L.WDL>:
  Lower.answer(Four.matches(material, Four.admissible, p), t, p)

def correct(+castling: Bool, +limit: Nat, +four: Nat, +three: Nat, +material: M.Class, +p: C.Position, root: A.Playable(material, p)) ->
    {probe(material, generate(castling, limit, four, three, material), p) == Some{V.value(p)} : Maybe<L.WDL>}:
  +t = generate(castling, limit, four, three, material)
  %Equal.sym(Bool, Four.matches(material, Four.admissible, p), True{}, Four.class_member(material, p, root)) :
    {Lower.answer(_, t, p) == Some{V.value(p)} : Maybe<L.WDL>}
  Equal.cong(L.WDL, Maybe<L.WDL>, v => Some{v}, Lower.score(t, p, C.clock(p)), V.value(p),
    Lower.score_correct(t, p, C.clock(p), {==}, generated(castling, limit, four, three, material)))

def full(+castling: Bool, +c: M.Class) -> B.Book: generate(castling, Castle.width(castling, I.max_width(c)), Castle.width(castling, 25n), Castle.width(castling, 20n), c)

def full_correct(+castling: Bool, +c: M.Class, +p: C.Position, root: A.Playable(c, p)) ->
    {probe(c, full(castling, c), p) == Some{V.value(p)} : Maybe<L.WDL>}:
  correct(castling, Castle.width(castling, I.max_width(c)), Castle.width(castling, 25n), Castle.width(castling, 20n), c, p, root)
