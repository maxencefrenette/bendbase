import Base
import ../laws/laws.bend as L
import ../laws/move_rules.bend as C
import ./four_man_index.bend as I
import ./four_man_material.bend as M
import ./wave_geometry.bend as G
import ./wave_index.bend as W
import ./wave_page.bend as B

# The trie uses a logical key (turn, kings, then officers). The page
# stores the same values in king rows and shares symmetric placements.
type Scheme is Data:
  Pawns{size: B.Size}
  RookPawn{across: Bool}
  Officers{pair: M.Pairing, width: Nat}

def size(s: Scheme) -> B.Size:
  match s:
    case Pawns{v}: v
    case RookPawn{_}: B.Mobile{}
    case Officers{_,_}: B.Pair{}

def canonical(+k: U32, sorted: Bool) -> U32:
  +a = I.square(k,13n)
  +b = I.square(k,19n)
  C.choose(sorted && U32.is_lt(b,a),U32.or(U32.and(k,8191),U32.or(U32.shln(b,13n),U32.shln(a,19n))),k)

# With no pawns or castling rights, reflections and rotations preserve play.
# Orient the white king in one board octant for the distance proposal. The
# checker validates each reuse against the decoded placements.
# A king on the long diagonal leaves one reflection undecided. The
# other king breaks that tie, so only one of the two regions is solved.
def transpose(+white: U32, +black: U32) -> Bool:
  U32.is_lt(C.rank(white), C.file(white)) ||
    (U32.is_eq(C.rank(white), C.file(white)) && U32.is_lt(C.rank(black), C.file(black)))

def triangle(+white: U32, black: U32) -> Bool:
  U32.is_lt(C.rank(white), 4) && Bool.not(transpose(white, black))

def reflection(+wk: U32) -> U32:
  U32.or(C.choose(U32.is_ge(C.file(wk), 4), 7, 0), C.choose(U32.is_ge(C.rank(wk), 4), 56, 0))

def swap_axes(+wk: U32, bk: U32, +mask: U32) -> Bool:
  transpose(U32.xor(wk, mask), U32.xor(bk, mask))

# Each square has a three-bit file and rank. Repeat the same reflection
# in all four six-bit fields before optionally exchanging files and ranks.
def transform(+k: U32, mask: U32, swap: Bool) -> U32:
  +fields = {532610 : U32}  # 1 at each field start (bits 1, 7, 13, 19)
  +files = U32.mul(7, fields)
  +v = U32.xor(k, U32.mul(mask, fields))
  +other = U32.or(U32.shln(U32.and(v, files), 3n), U32.and(U32.shrn(v, 3n), files))
  C.choose(swap, U32.or(U32.and(v, 1), other), v)

def orient(keep: Bool, +k: U32, +wk: U32, bk: U32, sort: Bool) -> U32:
  match keep:
    case True{}: k
    case False{}:
      +mask = reflection(wk)
      canonical(transform(k, mask, swap_axes(wk, bk, mask)), sort)

def representative(+k: U32, sort: Bool) -> U32:
  +wk = I.square(k, 1n)
  +bk = I.square(k, 7n)
  orient(U32.is_ne(U32.shrn(k, 25n), 0) || triangle(wk, bk), k, wk, bk, sort)

def pawns(size: B.Size, +k: U32) -> U32:
  match size:
    case B.Mobile{}: W.address(7n,I.square(k,1n),I.square(k,7n),I.square(k,13n),64,U32.and(k,1))
    case B.Kings{}: W.address(1n,I.square(k,1n),I.square(k,7n),64,64,U32.and(k,1))
    case B.Pair{}: k

def row(g: U32, +k: U32) -> U32:
  U32.or(U32.shln(g,13n),U32.or(U32.shln(I.square(k,13n),7n),
    U32.or(U32.shl(I.square(k,19n)),U32.and(k,1))))

# A legal king pair uses rows 0..461. Reserved king pairs carry a
# castling tag instead. Adjacent kings share a blank row at the end.
def reserved(+k: U32) -> U32: row(U32.add(462,I.square(k,1n)),k)

def paired(+k: U32, r: U32, ordinary: Bool) -> U32:
  match ordinary:
    case True{}:
      +a = I.square(k,1n)
      +b = I.square(k,7n)
      row(G.choose(G.far(a,b),W.group(a,b),511),k)
    case False{}: reserved(I.reserve(k,r))

def pair(+k: U32) -> U32:
  +r = U32.shrn(k,25n)
  paired(k,r,U32.is_zero(r))

# The four castling rows have equal king fields. Keep the four
# corresponding rows for the opposite file in the unused upper half
# of the diagonal. Ordinary positions use the same address on both files.
def right(tag: U32) -> Bool:
  match tag:
    case 1: True{}
    case 2: True{}
    case 4: True{}
    case 8: True{}
    case _: False{}

def castle_row(same: Bool, +tag: U32, across: Bool, k: U32) -> U32:
  match same:
    case False{}: k
    case True{}: G.choose(right(tag),U32.xor(k,G.choose(across,4160,0)),0)

def rook_pawn(across: Bool, +k: U32) -> U32:
  +a = I.square(k,1n)
  pawns(B.Mobile{},castle_row(U32.is_eq(a,I.square(k,7n)),a,across,k))

def location(s: Scheme, k: U32) -> U32:
  match s:
    case Pawns{v}: pawns(v,k)
    case RookPawn{across}: rook_pawn(across,k)
    case Officers{p,w}: pair(representative(I.unpacked(w,k),I.ordered_pair(p)))

def playable(+p: M.Pairing, +owner: Bool, +raw: U32) -> Bool:
  I.used(p,raw) && I.possible(U32.and(U32.shrn(raw,25n),15),p,owner,raw)

def available(s: Scheme, k: U32) -> Bool:
  match s:
    case Pawns{_}: True{}
    case RookPawn{_}: True{}
    case Officers{p,w}: playable(p,True{},I.unpacked(w,k))

def read(on: Bool, size: B.Size, t: B.Page, j: U32) -> L.WDL:
  match on:
    case False{}: L.Draw{}
    case True{}: B.read(size,t,j)

def score(+s: Scheme, t: B.Page, +k: U32) -> L.WDL:
  read(available(s,k),size(s),t,location(s,k))
