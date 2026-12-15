import Base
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
import ./pawn_table.bend as Pawn
import ./pawn_cache.bend as B
import ./proof.bend as Proof

def pawn_groups(pieces: List<&2, A.Piece>) -> List<&2, Plan.Group>:
  match pieces:
    case Nil{}: [Plan.WithPawns{True{}}, Plan.WithPawns{False{}}]
    case +x <> rest: Plan.WithOfficer{True{}, x} <> Plan.WithOfficer{False{}, x} <> pawn_groups(rest)

def groups(xs: List<&2, Plan.Group>, b: B.Book) -> B.Book:
  Pawn.groups(True{}, xs, 23n, b)

def groups_good(+xs: List<&2, Plan.Group>, +b: B.Book, good: B.Good(b)) -> B.Good(groups(xs, b)):
  Pawn.groups_good(True{}, xs, 23n, b, good)

# Promotions need the officer pairs. Two-pawn endings also need every
# officer-and-pawn ending. Captures use the same three-man book throughout.
def build(+w: Nat, +lower: B.Book, officers: List<&2, A.Pairing>, pawns: List<&2, Plan.Group>) -> B.Book:
  groups(pawns, Pawn.batch(Atlas.prepare(w), officers, w, lower, lower))

def built(+w: Nat, +lower: B.Book, +officers: List<&2, A.Pairing>, +pawns: List<&2, Plan.Group>, +base: B.Good(lower)) ->
    B.Good(build(w, lower, officers, pawns)):
  groups_good(pawns, Pawn.batch(Atlas.prepare(w), officers, w, lower, lower),
    Pawn.batch_good(Atlas.prepare(w), officers, w, lower, lower, base, base, Atlas.prepared(w)))

def officers(+xs: List<&2, A.Piece>) -> List<&2, A.Pairing>:
  List.append(&2, A.Pairing, Plan.all_pairs(xs, True{}), Plan.all_pairs(xs, False{}))

def generate() -> B.Book:
  +xs = Plan.officers()
  build(25n, Three.generate(), officers(xs), pawn_groups(xs))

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
