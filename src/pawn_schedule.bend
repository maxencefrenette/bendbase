import Base
import ../laws/move_rules.bend as C
import ./four_man_material.bend as A
import ./pawn_index.bend as I

type Group is Data:
  Lone{}
  WithOfficer{allied: Bool, piece: A.Piece}
  WithPawns{allied: Bool}

def group(pair: A.PawnEnding) -> Group:
  match pair:
    case A.LonePawn{}: Lone{}
    case A.Allied{A.Officer{x}}: WithOfficer{True{}, x}
    case A.Opposed{A.Officer{x}}: WithOfficer{False{}, x}
    case A.Allied{A.Pawn{}}: WithPawns{True{}}
    case A.Opposed{A.Pawn{}}: WithPawns{False{}}

def square(w: Bool, +distance: U32, file: U32) -> U32:
  U32.or(U32.shln(C.choose(w, U32.sub(7, distance), distance), 3n), file)

def single(g: Group, +w: Bool, s: U32) -> I.Layout:
  match g:
    case WithOfficer{allied, x}: I.WithPiece{w, s, Bool.not(Bool.xor(w, allied)), x}
    case _: I.Solo{w, s}

def one_pawn(n: Nat, +i: U32, +g: Group) -> List<&2, I.Layout>:
  match n:
    case 0n: []
    case 1n+j:
      +d = U32.inc(U32.shrn(i, 3n))
      +f = U32.and(i, 7)
      single(g, True{}, square(True{}, d, f)) <> single(g, False{}, square(False{}, d, f)) <> one_pawn(j, U32.inc(i), g)

def with_pawn(on: Bool, w: Bool, s: U32, v: Bool, d: U32, tail: List<&2, I.Layout>) -> List<&2, I.Layout>:
  match on:
    case False{}: tail
    case True{}: I.WithPawn{w, s, v, d} <> tail

def two_colors(allied: Bool, +d: U32, +e: U32, +f: U32, +g: U32, tail: List<&2, I.Layout>) -> List<&2, I.Layout>:
  match allied:
    case True{}:
      +w = square(True{}, d, f)
      +v = square(True{}, e, g)
      +a = square(False{}, d, f)
      +b = square(False{}, e, g)
      with_pawn(U32.is_lt(w, v), True{}, w, True{}, v, with_pawn(U32.is_lt(a, b), False{}, a, False{}, b, tail))
    case False{}:
      +w = square(True{}, d, f)
      +b = square(False{}, e, g)
      with_pawn(U32.is_ne(w, b), True{}, w, False{}, b, tail)

def files(n: Nat, +i: U32, +allied: Bool, +d: U32, +e: U32, tail: List<&2, I.Layout>) -> List<&2, I.Layout>:
  match n:
    case 0n: tail
    case 1n+j: two_colors(allied, d, e, U32.shrn(i, 3n), U32.and(i, 7), files(j, U32.inc(i), allied, d, e, tail))

def diagonal(on: Bool, allied: Bool, d: U32, e: U32, tail: List<&2, I.Layout>) -> List<&2, I.Layout>:
  match on:
    case True{}: files(64n, 0, allied, d, e, tail)
    case False{}: tail

def distances(n: Nat, +total: U32, +allied: Bool, tail: List<&2, I.Layout>) -> List<&2, I.Layout>:
  match n:
    case 0n: tail
    case 1n++j:
      +d = U32.inc(U32.from_nat(j))
      +e = U32.sub(total, d)
      diagonal(U32.is_ge(e, 1) && U32.is_le(e, 6), allied, d, e, distances(j, total, allied, tail))

# Process increasing total distance. Every nonpromoting push has already
# been solved when its starting slice is visited, including double pushes.
def two_pawns(n: Nat, +total: U32, +allied: Bool) -> List<&2, I.Layout>:
  match n:
    case 0n: []
    case 1n+j: distances(6n, total, allied, two_pawns(j, U32.inc(total), allied))

def layouts(+g: Group) -> List<&2, I.Layout>:
  match g:
    case Lone{}: one_pawn(48n, 0, Lone{})
    case WithOfficer{a, x}: one_pawn(48n, 0, WithOfficer{a, x})
    case WithPawns{a}: two_pawns(11n, 2, a)

def officers() -> List<&2, A.Piece>:
  [A.Queen{}, A.Rook{}, A.Bishop{}, A.Knight{}]

def companions(xs: List<&2, A.Piece>, +allied: Bool, +x: A.Piece, tail: List<&2, A.Pairing>) -> List<&2, A.Pairing>:
  match xs:
    case Nil{}: tail
    case y <> rest: A.pairing(allied, x, y) <> companions(rest, allied, x, tail)

def all_pairs(xs: List<&2, A.Piece>, +allied: Bool) -> List<&2, A.Pairing>:
  match xs:
    case Nil{}: []
    case +x <> +rest: companions(x <> rest, allied, x, all_pairs(rest, allied))

def promotions(g: Group) -> List<&2, A.Pairing>:
  match g:
    case Lone{}: []
    case WithOfficer{a, x}: companions(officers(), a, x, [])
    case WithPawns{a}: all_pairs(officers(), a)

def dependencies(g: Group) -> List<&2, Group>:
  match g:
    case Lone{}: []
    case WithOfficer{_, _}: [Lone{}]
    case WithPawns{+a}: [Lone{}, WithOfficer{a, A.Queen{}}, WithOfficer{a, A.Rook{}}, WithOfficer{a, A.Bishop{}}, WithOfficer{a, A.Knight{}}]

# A non-capturing push stays on its file. A capture or promotion uses a
# different material group. Group mirror files together so every copy of
# a position and its non-capturing children is local to one worker.
def edge(+a: U32) -> U32:
  +f = C.file(a)
  C.choose(U32.is_lt(f, 4), f, U32.xor(f, 7))

def file_sum(layout: I.Layout) -> U32:
  match layout:
    case I.Solo{_, a}: edge(a)
    case I.WithPiece{_, a, _, _}: edge(a)
    case I.WithPawn{_, a, _, b}: U32.add(edge(a), edge(b))

def bucket(+bit: U32, +value: U32, xs: List<&2, I.Layout>) -> List<&2, I.Layout>:
  match xs:
    case Nil{}: []
    case +s <> rest:
      List.filter.put(I.Layout, s, bucket(bit, value, rest), U32.is_eq(U32.and(file_sum(s), bit), value))
