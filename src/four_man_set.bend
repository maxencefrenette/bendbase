import Base
import ./wave_files.bend as Files
import ./officer_atlas.bend as Atlas
import ../laws/laws.bend as L
import ../laws/move_rules.bend as C
import ../laws/material.bend as Material
import ./four_man_table.bend as Four
import ./material_class.bend as M
import ./material_family.bend as Family
import ./four_man_material.bend as A
import ./three_man_set.bend as Three
import ./pawn_schedule.bend as Plan
import ./pawn_index.bend as I
import ./paired_pawn_slices.bend as Paired
import ./pawn_table.bend as Pawn
import ./pawn_cache.bend as B
import ./proof.bend as Proof

def pawn_groups(pieces: List<&2, A.Piece>) -> List<&2, Plan.Group>:
  match pieces:
    case Nil{}: [Plan.WithPawns{True{}}, Plan.WithPawns{False{}}]
    # Opposing material takes longer. Start those pawn files first.
    case +x <> rest: Plan.WithOfficer{False{}, x} <> Plan.WithOfficer{True{}, x} <> pawn_groups(rest)

# All eight officer-and-pawn materials have the same dependencies.
# A single certified move table serves their files and both two-pawn sets.
def stage(g: Plan.Group) -> Bool:
  match g:
    case Plan.WithPawns{_}: True{}
    case _: False{}

def select_stage(+second: Bool, xs: List<&2,Plan.Group>) -> List<&2,Plan.Group>:
  match xs:
    case Nil{}: []
    case +g <> rest:
      List.filter.put(Plan.Group,g,select_stage(second,rest),Bool.not(Bool.xor(second,stage(g))))

def extend(+mode: Paired.Mode, xs: List<&2,Plan.Group>, w: Nat, +b: B.Book) -> B.Book:
  B.union(Files.batch(mode,xs,w,b),b)

def extended(+mode: Paired.Mode, +xs: List<&2,Plan.Group>, +w: Nat, +b: B.Book, cert: Paired.Certified(mode),
    +good: B.Good(b)) -> B.Good(extend(mode,xs,w,b)):
  B.union_good(Files.batch(mode,xs,w,b),b,Files.batch_good(mode,xs,w,b,cert,good),good)

def complete(+mode: Paired.Mode, +xs: List<&2,Plan.Group>, +w: Nat, b: B.Book) -> B.Book:
  extend(mode,select_stage(True{},xs),w,extend(mode,select_stage(False{},xs),w,b))

def completed(+mode: Paired.Mode, +xs: List<&2,Plan.Group>, +w: Nat, +b: B.Book,
    +cert: Paired.Certified(mode), good: B.Good(b)) -> B.Good(complete(mode,xs,w,b)):
  +first = select_stage(False{},xs)
  extended(mode,select_stage(True{},xs),w,extend(mode,first,w,b),cert,extended(mode,first,w,b,cert,good))

def size(xs: List<&2,Plan.Group>) -> Nat:
  match xs:
    case Nil{}: 0n
    case _ <> _: 64n

def groups(+xs: List<&2, Plan.Group>, b: B.Book) -> B.Book:
  complete(Paired.prepare(Paired.enabled(size(xs)),23n),xs,23n,b)

def groups_good(+xs: List<&2, Plan.Group>, +b: B.Book, good: B.Good(b)) -> B.Good(groups(xs, b)):
  +n = size(xs)
  +on = Paired.enabled(n)
  completed(Paired.prepare(on,23n),xs,23n,b,Paired.certified(on,n,23n,{==}),good)

# Promotions need the officer pairs. Two-pawn endings also need every
# officer-and-pawn ending. Captures use the same three-man book throughout.
def build(+w: Nat, +lower: B.Book, officers: List<&2, A.Pairing>, pawns: List<&2, Plan.Group>) -> B.Book:
  groups(pawns, Pawn.batch(Atlas.prepare(w), officers, w, lower, lower))

def built(+w: Nat, +lower: B.Book, +officers: List<&2, A.Pairing>, +pawns: List<&2, Plan.Group>, +base: B.Good(lower)) ->
    B.Good(build(w, lower, officers, pawns)):
  groups_good(pawns, Pawn.batch(Atlas.prepare(w), officers, w, lower, lower),
    Pawn.batch_good(Atlas.prepare(w), officers, w, lower, lower, base, base, Atlas.prepared(w)))

# Equal officers fold by order or by color. Pair these lighter jobs
# with dissimilar officers to balance the workers sharing a label array.
def cost(p: A.Pairing) -> U32:
  match p:
    case A.Together{+x,+y}: C.choose(U32.is_eq(A.number(x),A.number(y)),A.number(x),U32.add(4,U32.add(A.number(x),A.number(y))))
    case A.Apart{+x,+y}: C.choose(U32.is_eq(A.number(x),A.number(y)),A.number(x),U32.add(4,U32.add(A.number(x),A.number(y))))

def heavier(a: A.Pairing, b: A.Pairing) -> Bool: U32.is_ge(cost(a),cost(b))

def interleave(xs: List<&2,A.Pairing>, ys: List<&2,A.Pairing>) -> List<&2,A.Pairing>:
  match xs ys:
    case Nil{} _: ys
    case _ Nil{}: xs
    case a <> rest b <> tail: b <> a <> interleave(rest,tail)

def balance(n: Nat, xs: List<&2,A.Pairing>, first: List<&2,A.Pairing>) -> List<&2,A.Pairing>:
  match n xs:
    case 1n++i p <> tail: balance(i,tail,p <> first)
    case _ _: interleave(first,xs)

# The two queen-and-rook classes are the most expensive. Leave them
# unpaired, and match each remaining class to one at the other extreme.
def distribute(xs: List<&2,A.Pairing>, n: Nat) -> List<&2,A.Pairing>:
  match xs:
    case x <> y <> tail: x <> y <> balance(Nat.sub(n,1n),tail,[])
    case _: xs

def officers(+xs: List<&2,A.Piece>) -> List<&2,A.Pairing>:
  +ps = List.append(&2,A.Pairing,Plan.all_pairs(xs,True{}),Plan.all_pairs(xs,False{}))
  distribute(List.sort(~A.Pairing,~heavier,ps),Nat.div(List.length(&2,A.Pairing,ps),2n))

def continue_with(w: Nat, +xs: List<&2,A.Piece>, checks: Atlas.Checks, first: Paired.Mode & B.Book) -> B.Book:
  (mode,+lower) = first
  complete(mode,pawn_groups(xs),23n,Pawn.batch(checks,officers(xs),w,lower,lower))

# Prepare the officer symmetries while solving the smaller materials.
def through(+w: Nat, +xs: List<&2,A.Piece>, ls: List<&2,I.Layout>, width: Nat) -> B.Book:
  checks first = Atlas.prepare(w) Three.start(xs,ls,width)
  continue_with(w,xs,checks,first)

def verified(+w: Nat, +xs: List<&2,A.Piece>, +ls: List<&2,I.Layout>, +width: Nat) -> B.Good(through(w,xs,ls,width)):
  +lower = Three.build(xs,ls,width)
  +good = Three.built(xs,ls,width)
  +checks = Atlas.prepare(w)
  completed(Three.prepare(ls),pawn_groups(xs),23n,Pawn.batch(checks,officers(xs),w,lower,lower),Three.prepared(ls),
    Pawn.batch_good(checks,officers(xs),w,lower,lower,good,good,Atlas.prepared(w)))

def generate() -> B.Book:
  through(25n,Plan.officers(),Plan.layouts(Plan.Lone{}),24n)

def officer(castle: Bool, entry: Maybe<&2, B.Entry>) -> Maybe<&2, L.Table>:
  match entry:
    case Some{B.Pair{w, p, t}}: Some{Proof.Generated{castle, Proof.FourMan{w, p, t}}}
    case _: None{}

def family(+b: B.Book, castle: Bool, f: A.Family) -> Maybe<&2, L.Table>:
  match f:
    case A.Four{p}: officer(castle, B.find(b, B.pair_key(p)))
    case A.Pawns{p}: Some{Proof.Generated{castle, Proof.PawnTable{p, b}}}
    case _: None{}

def select(b: B.Book, castle: Bool, m: M.Class, n: Nat) -> Maybe<&2, L.Table>:
  match n:
    case 4n: family(b, castle, Family.family(m))
    case _: None{}

def table(b: B.Book, kind: L.TableKind) -> Maybe<&2, L.Table>:
  match kind:
    case L.TableKind{castle, white, black}:
      +m = {M.Versus{white, black} : M.Class}
      select(b, castle, m, M.piece_count(m))

# A selected table answers every playable position of its stored material.
# An incomplete book can have a missing officer entry.
def Valid(+p: C.Position, m: Maybe<&2, L.Table>) -> Type:
  match m:
    case Some{Proof.Generated{+c, Proof.FourMan{+w, +pair, +t}}}:
      A.Playable(A.material(pair), p) -> {L.probe(Proof.Generated{c, Proof.FourMan{w, pair, t}}, p) == Some{L.value(p)} : Maybe<L.WDL>}
    case Some{Proof.Generated{+c, Proof.PawnTable{+pair, +b}}}:
      A.Playable(A.pawn_material(pair), p) -> {L.probe(Proof.Generated{c, Proof.PawnTable{pair, b}}, p) == Some{L.value(p)} : Maybe<L.WDL>}
    case _: Unit

def officer_valid(+p: C.Position, +e: Maybe<&2, B.Entry>, +good: B.Found(e)) -> Valid(p, officer(L.has_castling_rights(p), e)):
  match e:
    case Some{B.Pair{+w, +pair, +t}}:
      root => Proof.probe_selected(L.has_castling_rights(p), Proof.FourMan{w, pair, t}, p,
        Proof.four_table_correct(w, t, pair, p, root, +q => admitted => Four.valid_probe(w, pair, t, q, good, admitted)))
    case None{}: Unit{}
    case Some{B.Single{_}}: Unit{}
    case Some{B.Slice{_, _, _, _}}: Unit{}
    case Some{B.ReflectedSlice{_, _, _, _}}: Unit{}

def family_valid(+b: B.Book, +f: A.Family, +p: C.Position, +good: B.Good(b)) -> Valid(p, family(b, L.has_castling_rights(p), f)):
  match f:
    case A.Four{+pair}:
      +k = B.pair_key(pair)
      officer_valid(p, B.find(b, k), B.found(b, k, good))
    case A.Pawns{+pair}:
      root => Proof.probe_selected(L.has_castling_rights(p), Proof.PawnTable{pair, b}, p, Pawn.valid_probe(pair, b, p, root, good))
    case A.Kings{}: Unit{}
    case A.Three{_}: Unit{}

def selected(+b: B.Book, +m: M.Class, +n: Nat, +p: C.Position, good: B.Good(b)) -> Valid(p, select(b, L.has_castling_rights(p), m, n)):
  match n:
    case 0n: Unit{}
    case 1n: Unit{}
    case 2n: Unit{}
    case 3n: Unit{}
    case 4n: family_valid(b, Family.family(m), p, good)
    case 5n+_: Unit{}

def correct(+b: B.Book, +white: Material.Army, +black: Material.Army, +p: C.Position, good: B.Good(b)) ->
    Valid(p, table(b, L.TableKind{L.has_castling_rights(p), white, black})):
  +m = {M.Versus{white, black} : M.Class}
  selected(b, m, M.piece_count(m), p, good)
