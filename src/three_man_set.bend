import Base
import ./wave_files.bend as Files
import ./paired_pawn_slices.bend as Pair
import ../laws/laws.bend as L
import ../laws/material.bend as Material
import ../laws/move_rules.bend as C
import ./proof.bend as Proof
import ./bare_board.bend as Bare
import ./material_class.bend as M
import ./material_family.bend as Family
import ./four_man_material.bend as A
import ./pawn_index.bend as I
import ./pawn_schedule.bend as Plan
import ./pawn_table.bend as Pawn
import ./pawn_cache.bend as B
import ./three_man_table.bend as Officer

# Keep the four promotion tables in the output directory as the pawn slices
# are added. The rook table holds both the ordinary and castling-rights keys.
def prepare(+layouts: List<&2, I.Layout>) -> Pair.Mode:
  Pair.prepare(Pair.enabled(Pair.depth(layouts)),13n)

def prepared(+layouts: List<&2, I.Layout>) -> Pair.Certified(prepare(layouts)):
  +n = Pair.depth(layouts)
  Pair.certified(Pair.enabled(n),n,13n,{==})

# Validate the pawn symmetries and solve the promotion tables in
# parallel. The same move catalogue serves all larger pawn endings.
def start(pieces: List<&2, A.Piece>, +layouts: List<&2, I.Layout>, width: Nat) -> Pair.Mode & B.Book:
  +mode officers = prepare(layouts) Pawn.singles(pieces, width, B.Empty{})
  (mode,Files.alone(mode,layouts,officers))

def book(first: Pair.Mode & B.Book) -> B.Book:
  (_,b) = first
  b

def build(pieces: List<&2, A.Piece>, layouts: List<&2, I.Layout>, width: Nat) -> B.Book:
  book(start(pieces,layouts,width))

def built(+pieces: List<&2, A.Piece>, +layouts: List<&2, I.Layout>, +width: Nat) -> B.Good(build(pieces, layouts, width)):
  +officers = Pawn.singles(pieces, width, B.Empty{})
  +ok = Pawn.singles_good(pieces, width, B.Empty{}, Unit{})
  Files.independent(prepare(layouts),layouts,officers,prepared(layouts),ok)

def generate() -> B.Book: build(Plan.officers(), Plan.layouts(Plan.Lone{}), 24n)

def material(book: B.Book, extra: A.Partner) -> Proof.Tablebase:
  match extra:
    case A.Pawn{}: Proof.PawnTable{A.LonePawn{}, book}
    case A.Officer{+x}: Proof.ThreeMan{x, Pawn.single(B.find(book, B.single_key(x)))}

def family(book: B.Book, castling: Bool, f: A.Family) -> Maybe<&2, L.Table>:
  match f:
    case A.Three{x}: Some{Proof.Generated{castling, material(book, A.Officer{x})}}
    case A.Pawns{A.LonePawn{}}: Some{Proof.Generated{castling, material(book, A.Pawn{})}}
    case _: None{}

def select(book: B.Book, castling: Bool, m: M.Class, n: Nat) -> Maybe<&2, L.Table>:
  match n:
    case 3n: family(book, castling, Family.family(m))
    case _: None{}

def table(book: B.Book, kind: L.TableKind) -> Maybe<&2, L.Table>:
  match kind:
    case L.TableKind{castling, white, black}:
      +m = {M.Versus{white, black} : M.Class}
      select(book, castling, m, M.piece_count(m))

# Every possible third man selects the same stored material in either army.
# The selected public table carries the caller's castling flag.
def selected(+book: B.Book, +castling: Bool, +extra: A.Partner) ->
    {table(book, L.TableKind{castling, Material.add(A.companion(extra), Bare.empty_army()), Bare.empty_army()}) ==
     Some{Proof.Generated{castling, material(book, extra)}} : Maybe<&2, L.Table>} &
    {table(book, L.TableKind{castling, Bare.empty_army(), Material.add(A.companion(extra), Bare.empty_army())}) ==
     Some{Proof.Generated{castling, material(book, extra)}} : Maybe<&2, L.Table>}:
  match extra:
    case A.Pawn{}: ({==}, {==})
    case A.Officer{A.Queen{}}: ({==}, {==})
    case A.Officer{A.Rook{}}: ({==}, {==})
    case A.Officer{A.Bishop{}}: ({==}, {==})
    case A.Officer{A.Knight{}}: ({==}, {==})

def layout(extra: A.Partner) -> M.Class:
  match extra:
    case A.Pawn{}: A.pawn_material(A.LonePawn{})
    case A.Officer{x}: A.single_material(x)

def correct(+book: B.Book, +extra: A.Partner, +p: C.Position, +good: B.Good(book), root: A.Playable(layout(extra), p)) ->
    {L.probe(Proof.Generated{L.has_castling_rights(p), material(book, extra)}, p) == Some{L.value(p)} : Maybe<L.WDL>}:
  match extra:
    case A.Pawn{}:
      Proof.probe_selected(L.has_castling_rights(p), material(book, extra), p, Pawn.valid_probe(A.LonePawn{}, book, p, root, good))
    case A.Officer{+x}:
      +e = B.find(book, B.single_key(x))
      +t = Pawn.single(e)
      +ok = Pawn.single_good(e, B.found(book, B.single_key(x), good))
      Proof.probe_selected(L.has_castling_rights(p), material(book, extra), p,
        Proof.three_correct(+k => t, x, p, root, +piece => +q => admitted => Officer.valid_probe(piece, t, q, ok, admitted)))
