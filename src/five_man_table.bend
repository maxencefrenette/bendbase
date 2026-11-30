import Base
import ../laws/laws.bend as L
import ../laws/material.bend as M
import ../laws/move_rules.bend as C
import ./five_man_index.bend as I
import ./five_man_schedule.bend as Plan
import ./five_man_layers.bend as Layers
import ./four_man_material.bend as A
import ./four_man_table.bend as Four
import ./material_family.bend as Family
import ./pawn_cache.bend as B
import ./pawn_index.bend as Pawn
import ./pawn_schedule.bend as Small
import ./pawn_table.bend as Lower
import ./pawn_value.bend as V
import ./table_layout.bend as Layout
import ./wdl_trie.bend as T

# A double push can leave a target for exactly one reply. Every clock-zero
# plane therefore uses the same ordinary clock-one table for its quiet edges.
def targets(ps: I.Pawns) -> List<&2, U32>:
  match ps:
    case Nil{}: [64]
    case +id <> rest:
      +ep = Pawn.target(I.white(id), I.square(id))
      List.filter.put(U32, ep, targets(rest), U32.is_ne(ep, 64))

def planes(eps: List<&2, U32>, +id: U32, +w: Nat, +s: Layout.Layout, +cache: B.Stock, +prev: T.Table, b: B.Book) -> B.Book:
  match eps:
    case Nil{}: b
    case +ep <> rest:
      k = I.plane_key(id, ep)
      t = Layers.sweep(w, 1, 0, w, s, ep, cache, 0n, prev)
      planes(rest, id, w, s, cache, prev, B.insert(30n, k, B.Slice{w, s, ep, t}, b))

def planes_good(+eps: List<&2, U32>, +id: U32, +w: Nat, +s: Layout.Layout, +cache: B.Stock, +prev: T.Table, +b: B.Book,
                +stock: B.Sound(cache), +valid: B.Valid(w, s, 64, 1n, prev), good: B.Good(b)) -> B.Good(planes(eps, id, w, s, cache, prev, b)):
  match eps:
    case Nil{}: good
    case +ep <> +rest:
      +k = I.plane_key(id, ep)
      +e = {B.Slice{w, s, ep, Layers.sweep(w, 1, 0, w, s, ep, cache, 0n, prev)} : B.Entry}
      proof = Layers.swept(w, 1, 0, w, s, ep, cache, 0n, prev, {==}, valid, stock)
      planes_good(rest, id, w, s, cache, prev, B.insert(30n, k, e, b), stock, valid, B.inserted(30n, k, e, b, proof, good))

def slice(+w: Nat, +gs: I.Groups, +ps: I.Pawns, +cache: B.Stock, b: B.Book) -> B.Book:
  +s = {Layout.FiveMan{gs, ps} : Layout.Layout}
  prev = Layers.previous(Nat.is_le(w, 19n), w, s, cache)
  planes(targets(ps), I.slice_id(I.tokens(gs, ps)), w, s, cache, prev, b)

def slice_good(+w: Nat, +gs: I.Groups, +ps: I.Pawns, +cache: B.Stock, +b: B.Book, +stock: B.Sound(cache), good: B.Good(b)) ->
    B.Good(slice(w, gs, ps, cache, b)):
  +s = {Layout.FiveMan{gs, ps} : Layout.Layout}
  +reuse = Nat.is_le(w, 19n)
  planes_good(targets(ps), I.slice_id(I.tokens(gs, ps)), w, s, cache, Layers.previous(reuse, w, s, cache), b, stock,
    Layers.previous_good(reuse, w, s, cache, stock), good)

def fill(ls: Plan.Layouts, +w: Nat, +gs: I.Groups, +lower: B.Book, +current: B.Book) -> B.Book:
  match ls:
    case Nil{}: current
    case ps <> rest: fill(rest, w, gs, lower, slice(w, gs, ps, B.Stock{lower, current}, current))

def filled(+ls: Plan.Layouts, +w: Nat, +gs: I.Groups, +lower: B.Book, +current: B.Book, +base: B.Good(lower), +good: B.Good(current)) ->
    B.Good(fill(ls, w, gs, lower, current)):
  match ls:
    case Nil{}: good
    case +ps <> +rest:
      +cache = {B.Stock{lower, current} : B.Stock}
      filled(rest, w, gs, lower, slice(w, gs, ps, cache, current), base, slice_good(w, gs, ps, cache, current, (base, good), good))

def side(limit: Nat, +c: M.Class, +first_white: Bool, lower: B.Book) -> B.Book:
  +gs = I.groups(c, first_white)
  fill(Plan.layouts(Plan.colors(c, first_white)), Nat.min(limit, I.width(gs)), gs, lower, B.Empty{})

def side_good(+limit: Nat, +c: M.Class, +first_white: Bool, +lower: B.Book, good: B.Good(lower)) -> B.Good(side(limit, c, first_white, lower)):
  +gs = I.groups(c, first_white)
  filled(Plan.layouts(Plan.colors(c, first_white)), Nat.min(limit, I.width(gs)), gs, lower, B.Empty{}, good, Unit{})

def build(+limit: Nat, +c: M.Class, +lower: B.Book) -> B.Book:
  white black = side(limit, c, True{}, lower) side(limit, c, False{}, lower)
  B.union(white, black)

def built(+limit: Nat, +c: M.Class, +lower: B.Book, +good: B.Good(lower)) -> B.Good(build(limit, c, lower)):
  B.union_good(side(limit, c, True{}, lower), side(limit, c, False{}, lower), side_good(limit, c, True{}, lower, good), side_good(limit, c, False{}, lower, good))

def smaller(f: A.Family, four: Nat, three: Nat, +b: B.Book) -> B.Book:
  match f:
    case A.Kings{}: b
    case A.Three{x}: Lower.singles([x], three, b)
    case A.Four{pair}: Lower.pairs([pair], four, b, b)
    case A.Pawns{pair}: Lower.fill(Small.layouts(Small.group(pair)), four, B.Empty{}, b)

def smaller_good(+f: A.Family, +four: Nat, +three: Nat, +b: B.Book, +good: B.Good(b)) -> B.Good(smaller(f, four, three, b)):
  match f:
    case A.Kings{}: good
    case A.Three{+x}: Lower.singles_good([x], three, b, good)
    case A.Four{+pair}: Lower.pairs_good([pair], four, b, b, good, good)
    case A.Pawns{+pair}: Lower.filled(Small.layouts(Small.group(pair)), four, B.Empty{}, b, Unit{}, good)

def dependency(five: Bool, limit: Nat, four: Nat, three: Nat, c: M.Class, +b: B.Book) -> B.Book:
  match five:
    case False{}: smaller(Family.family(c), four, three, b)
    case True{}: B.union(build(limit, c, b), b)

def dependency_good(+five: Bool, +limit: Nat, +four: Nat, +three: Nat, +c: M.Class, +b: B.Book, +good: B.Good(b)) ->
    B.Good(dependency(five, limit, four, three, c, b)):
  match five:
    case False{}: smaller_good(Family.family(c), four, three, b, good)
    case True{}: B.union_good(build(limit, c, b), b, built(limit, c, b, good), good)

def prepare(cs: Plan.Classes, +limit: Nat, +four: Nat, +three: Nat, b: B.Book) -> B.Book:
  match cs:
    case Nil{}: b
    case +c <> rest: prepare(rest, limit, four, three, dependency(Nat.is_eq(M.piece_count(c), 5n), limit, four, three, c, b))

def prepared(+cs: Plan.Classes, +limit: Nat, +four: Nat, +three: Nat, +b: B.Book, good: B.Good(b)) ->
    B.Good(prepare(cs, limit, four, three, b)):
  match cs:
    case Nil{}: good
    case +c <> +rest:
      +five = Nat.is_eq(M.piece_count(c), 5n)
      prepared(rest, limit, four, three, dependency(five, limit, four, three, c, b), dependency_good(five, limit, four, three, c, b, good))

def generate(+limit: Nat, four: Nat, three: Nat, +material: M.Class) -> B.Book:
  build(limit, material, prepare(Plan.dependencies(material), limit, four, three, B.Empty{}))

def generated(+limit: Nat, +four: Nat, +three: Nat, +material: M.Class) -> B.Good(generate(limit, four, three, material)):
  +cs = Plan.dependencies(material)
  built(limit, material, prepare(cs, limit, four, three, B.Empty{}), prepared(cs, limit, four, three, B.Empty{}, Unit{}))

def probe(material: M.Class, t: B.Book, +p: C.Position) -> Maybe<L.WDL>:
  Lower.answer(Four.matches(material, Four.admissible, p), t, p)

def correct(+limit: Nat, +four: Nat, +three: Nat, +material: M.Class, +p: C.Position, root: A.Playable(material, p)) ->
    {probe(material, generate(limit, four, three, material), p) == Some{V.value(p)} : Maybe<L.WDL>}:
  +t = generate(limit, four, three, material)
  %Equal.sym(Bool, Four.matches(material, Four.admissible, p), True{}, Four.class_member(material, p, root)) :
    {Lower.answer(_, t, p) == Some{V.value(p)} : Maybe<L.WDL>}
  Equal.cong(L.WDL, Maybe<L.WDL>, v => Some{v}, Lower.score(t, p, C.clock(p)), V.value(p),
    Lower.score_correct(t, p, C.clock(p), {==}, generated(limit, four, three, material)))
