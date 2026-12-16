import Base
import ../laws/move_rules.bend as C
import ./four_man_material.bend as A
import ./four_man_index.bend as Four
import ./color_reflection.bend as Reflect
import ./three_man_index.bend as I
import ./castling.bend as Castle
import ./material_weight.bend as W
import ./pawn_value.bend as V

# Quiet moves keep these pawn squares fixed. Only kings, the side to move
# and (when present) the mobile officer enter the per-slice address.
type Layout is Data:
  Solo{white: Bool, pawn: U32}
  WithPiece{white: Bool, pawn: U32, owner: Bool, piece: A.Piece}
  WithPawn{white: Bool, pawn: U32, other_white: Bool, other: U32}

def order(swap: Bool, w: Bool, a: U32, v: Bool, b: U32) -> Layout:
  match swap:
    case False{}: WithPawn{w, a, v, b}
    case True{}: WithPawn{v, b, w, a}

def ordered(+w: Bool, +a: U32, +v: Bool, +b: U32) -> Layout:
  swap = (Bool.not(w) && v) || (Bool.not(Bool.xor(w, v)) && U32.is_lt(b, a))
  order(swap, w, a, v, b)

def width(layout: Layout) -> Nat:
  match layout:
    case WithPiece{_, _, _, _}: 19n
    case _: 13n

def pawn_id(w: Bool, s: U32) -> U32:
  U32.or(s, C.choose(w, 64, 0))

# Officer tokens occupy 0..7, below every legal pawn square.
def officer_id(w: Bool, x: A.Piece) -> U32:
  U32.or(C.choose(w, 4, 0), A.piece_id(x))

def token(+w: Bool, s: U32, k: C.KindOfMan) -> U32:
  match k:
    case C.Pawn{}: pawn_id(w, s)
    case x: officer_id(w, A.officer(x))

# Bits 0..6 identify the first pawn, 7..13 the second man, 14..15 the layout.
def id(layout: Layout) -> U32:
  match layout:
    case Solo{w, s}: pawn_id(w, s)
    case WithPiece{w, s, owner, piece}: U32.or(16384, U32.or(pawn_id(w, s), U32.shln(pawn_id(owner, A.piece_id(piece)), 7n)))
    case WithPawn{w, s, v, d}: U32.or(32768, U32.or(pawn_id(w, s), U32.shln(pawn_id(v, d), 7n)))

def reflected(s: Layout) -> Layout:
  match s:
    case Solo{w, a}: Solo{Bool.not(w), Reflect.square(a)}
    case WithPiece{w, a, v, k}: WithPiece{Bool.not(w), Reflect.square(a), Bool.not(v), k}
    case WithPawn{w, a, v, b}: ordered(Bool.not(w), Reflect.square(a), Bool.not(v), Reflect.square(b))

# Rank reflection exchanges colors. File reflection does not. Keep the
# choice of file orientation invariant under a change of colors.
def across(s: Layout) -> Layout:
  match s:
    case Solo{w, a}: Solo{w, U32.xor(a, 7)}
    case WithPiece{w, a, v, k}: WithPiece{w, U32.xor(a, 7), v, k}
    case WithPawn{w, a, v, b}: ordered(w, U32.xor(a, 7), v, U32.xor(b, 7))

def file_order(s: Layout) -> U32:
  match s:
    case Solo{_, a}: U32.shl(C.file(a))
    case WithPiece{_, a, _, _}: U32.shl(C.file(a))
    case WithPawn{_, a, _, b}: U32.add(C.file(a), C.file(b))

def wing(s: Layout) -> Bool: U32.is_gt(file_order(s), 7)

# When the two pawns have the same distance to promotion, use the
# canonical files to break the tie. On opposite files only pair colors.
def second_army(opposed: Bool, white: Bool, +a: U32, +b: U32) -> Bool:
  match opposed:
    case False{}: Bool.not(white)
    case True{}:
      +mask = C.choose(U32.is_gt(U32.add(C.file(a), C.file(b)), 7), 7, 0)
      U32.is_gt(U32.xor(b, mask), U32.xor(Reflect.square(a), mask))

def mirrored(s: Layout) -> Bool:
  match s:
    case Solo{w, _}: Bool.not(w)
    case WithPiece{w, _, _, _}: Bool.not(w)
    case WithPawn{+w, a, v, b}: second_army(Bool.xor(w, v), w, a, b)

def by_color(flip: Bool, s: Layout, k: U32) -> U32:
  match flip s:
    case False{} _: k
    case True{} WithPiece{_, _, _, _}: Reflect.mobile(k)
    case True{} _: Reflect.kings(k)

# Castling slots always retain their physical files. A king or rook move
# which loses the last right enters the ordinary reflected address space.
def by_file(flip: Bool, s: Layout, k: U32) -> U32:
  match flip s:
    case False{} _: k
    case True{} WithPiece{_, _, _, _}: U32.xor(k, 58254)
    case True{} _: U32.xor(k, 910)

def orient_mobile(flip: Bool, +s: Layout, k: U32, r: U32) -> U32:
  by_file(wing(s) && U32.is_eq(r, 0), s, by_color(flip, s, k))

def orient_rights(flip: Bool, r: U32) -> U32:
  match flip:
    case False{}: r
    case True{}: Reflect.rights(r)

def mobile(p: C.Position) -> U32:
  match p:
    case C.Pos{b, w, _, _, _}: U32.or(U32.shl(U32.and(I.squares(b, 0), 262143)), C.choose(w, 1, 0))

def extras(layout: Layout, b: C.Board, k: U32) -> C.Board:
  match layout:
    case Solo{w, s}: C.put(b, s, C.Man{w, C.Pawn{}})
    case WithPiece{w, s, owner, kind}: C.put(C.put(b, s, C.Man{w, C.Pawn{}}), Four.square(k, 13n), C.Man{owner, A.kind(kind)})
    case WithPawn{w, s, v, d}: C.put(C.put(b, s, C.Man{w, C.Pawn{}}), d, C.Man{v, C.Pawn{}})

def kings(+k: U32) -> C.Board:
  empty = List.replicate(C.Cell, 64n, C.Vacant{})
  C.put(C.put(empty, Four.square(k, 1n), C.Man{True{}, C.King{}}), Four.square(k, 7n), C.Man{False{}, C.King{}})

def position(+layout: Layout, +k: U32, ep: U32, h: Nat) -> C.Position:
  C.Pos{extras(layout, kings(k), k), I.bit(k, 1), 0, ep, h}

def clear_of_kings(+s: U32, +k: U32) -> Bool:
  U32.is_ne(s, Four.square(k, 1n)) && U32.is_ne(s, Four.square(k, 7n))

def distinct(layout: Layout, +k: U32) -> Bool:
  match layout:
    case Solo{_, +s}: U32.is_ne(Four.square(k, 1n), Four.square(k, 7n)) && clear_of_kings(s, k)
    case WithPiece{_, +s, _, _}:
      +d = Four.square(k, 13n)
      U32.is_ne(Four.square(k, 1n), Four.square(k, 7n)) && clear_of_kings(s, k) && clear_of_kings(d, k) && U32.is_ne(s, d)
    case WithPawn{_, +s, _, +d}:
      U32.is_ne(Four.square(k, 1n), Four.square(k, 7n)) && clear_of_kings(s, k) && clear_of_kings(d, k) && U32.is_ne(s, d)

def usable(+layout: Layout, +k: U32, p: C.Position) -> Bool:
  distinct(layout, k) && Bool.not(V.legacy(W.pieces(p)))

def enabled(+layout: Layout, +k: U32) -> Bool:
  usable(layout, k, position(layout, k, 64, 0n))

def target(+white: Bool, +s: U32) -> U32:
  C.choose(U32.is_eq(C.rank(s), C.choose(white, 3, 4)), C.choose(white, U32.sub(s, 8), U32.add(s, 8)), 64)

def first_ep(layout: Layout) -> U32:
  match layout:
    case Solo{w, s}: target(w, s)
    case WithPiece{w, s, _, _}: target(w, s)
    case WithPawn{w, s, _, _}: target(w, s)

def second_ep(layout: Layout) -> U32:
  match layout:
    case WithPawn{_, _, w, s}: target(w, s)
    case _: 64

# Smaller tables distinguish lone men and pairs. All grouped tables use
# the same multiset of colored officer kinds and fixed pawn squares.
type Men is Data:
  Empty{}
  One{w: Bool, square: U32, kind: C.KindOfMan}
  Two{w: Bool, square: U32, kind: C.KindOfMan, v: Bool, other: U32, second: C.KindOfMan}
  Grouped{tokens: List<&2, U32>}

def add(w: Bool, s: U32, k: C.KindOfMan, men: Men) -> Men:
  match men:
    case Empty{}: One{w, s, k}
    case One{v, d, j}: Two{w, s, k, v, d, j}
    case Two{v, d, j, u, e, l}: Grouped{[token(w, s, k), token(v, d, j), token(u, e, l)]}
    case Grouped{xs}: Grouped{token(w, s, k) <> xs}

def include(w: Bool, s: U32, k: C.KindOfMan, rest: Men) -> Men:
  match k:
    case C.King{}: rest
    case x: add(w, s, x, rest)

def men(b: C.Board, +s: U32) -> Men:
  match b:
    case Nil{}: Empty{}
    case C.Vacant{} <> t: men(t, U32.inc(s))
    case C.Man{w, k} <> t: include(w, s, k, men(t, U32.inc(s)))

# In a one-rook pawn slice a castling right fixes the rook and its king.
# Store the free king and turn in slots where the two kings would coincide.
def reserve(+k: U32, r: U32) -> U32:
  match r:
    case 0: k
    case +bits:
      +other = C.choose(U32.is_lt(bits, 4), Four.square(k, 7n), Four.square(k, 1n))
      U32.or(U32.and(k, 1), U32.or(U32.shln(bits, 1n), U32.or(U32.shln(bits, 7n), U32.shln(other, 13n))))

# The four castling codes occupy otherwise impossible king pairs.
def reserved(+k: U32) -> U32:
  +w = Four.square(k, 1n)
  # Each right occupies one of the low four bits. The zero tag also
  # yields zero, so it needs no separate test.
  single = U32.is_zero(U32.and(w,U32.sub(w,1))) && U32.is_lt(w,16)
  C.choose(U32.is_eq(w,Four.square(k,7n)) && single,w,0)

def restore(+k: U32, r: U32) -> U32:
  match r:
    case 0: k
    case +bits:
      +other = Four.square(k, 13n)
      +white = U32.is_lt(bits, 4)
      U32.or(U32.and(k, 1), U32.or(U32.shln(C.choose(white, 4, other), 1n), U32.or(U32.shln(C.choose(white, other, 60), 7n),
        U32.shln(Four.corner(U32.ctz(bits)), 13n))))

def stored_width(castling: Bool, +s: Layout) -> Nat:
  match s:
    case WithPiece{_, _, _, A.Rook{}}: 19n
    case _: Castle.width(castling, width(s))
