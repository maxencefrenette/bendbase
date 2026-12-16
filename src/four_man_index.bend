import Base
import ../laws/move_rules.bend as C
import ./four_man_material.bend as M
import ./three_man_index.bend as I
import ./color_reflection.bend as Reflect

# The low 25 bits hold the turn, kings and extras. Bits 25..28 hold castling
# rights. Equal pieces on one side use square order.
def first_kind(pair: M.Pairing) -> C.KindOfMan:
  match pair:
    case M.Together{a, _}: M.kind(a)
    case M.Apart{a, _}: M.kind(a)

def second_kind(pair: M.Pairing) -> C.KindOfMan:
  match pair:
    case M.Together{_, b}: M.kind(b)
    case M.Apart{_, b}: M.kind(b)

def second_color(pair: M.Pairing, owner: Bool) -> Bool:
  match pair:
    case M.Together{_, _}: owner
    case M.Apart{_, _}: Bool.not(owner)

def square(+k: U32, offset: Nat) -> U32:
  U32.and(U32.shrn(k, offset), 63)

def decode(+pair: M.Pairing, +owner: Bool, +k: U32, h: Nat) -> C.Position:
  empty = List.replicate(C.Cell, 64n, C.Vacant{})
  kings = C.put(C.put(empty, square(k, 1n), C.Man{True{}, C.King{}}), square(k, 7n), C.Man{False{}, C.King{}})
  first = C.put(kings, square(k, 13n), C.Man{owner, first_kind(pair)})
  C.Pos{C.put(first, square(k, 19n), C.Man{second_color(pair, owner), second_kind(pair)}), I.bit(k, 1), U32.and(U32.shrn(k, 25n), 15), 64, h}

def position(+pair: M.Pairing, +owner: Bool, k: U32, h: Nat) -> C.Position:
  match k:
    case U32{bits}: decode(pair, owner, U32{bits}, h)

def distinct(+k: U32) -> Bool:
  +w = square(k, 1n)
  +b = square(k, 7n)
  +x = square(k, 13n)
  +y = square(k, 19n)
  U32.is_ne(w, b) && U32.is_ne(w, x) && U32.is_ne(w, y) && U32.is_ne(b, x) && U32.is_ne(b, y) && U32.is_ne(x, y)

def same(a: C.KindOfMan, b: C.KindOfMan) -> Bool:
  match a b:
    case C.Queen{} C.Queen{}: True{}
    case C.Rook{} C.Rook{}: True{}
    case C.Bishop{} C.Bishop{}: True{}
    case C.Knight{} C.Knight{}: True{}
    case _ _: False{}

def ordered_pair(p: M.Pairing) -> Bool:
  match p:
    case M.Together{a, b}: U32.is_eq(M.piece_id(a), M.piece_id(b))
    case M.Apart{_, _}: False{}

def arranged(sorted: Bool, +k: U32) -> Bool:
  distinct(k) && (Bool.not(sorted) || U32.is_lt(square(k, 13n), square(k, 19n)))

def used(pair: M.Pairing, +k: U32) -> Bool: arranged(ordered_pair(pair), k)

# Only a rook on its original square with its king at home supplies a right.
def rook_right(piece: M.Piece, +white: Bool, king: U32, square: U32) -> U32:
  match piece:
    case M.Rook{}:
      C.choose(U32.is_eq(king, C.choose(white, 4, 60)), U32.and(C.rook_bit(square), C.choose(white, 3, 12)), 0)
    case _: 0

def rights_for(+a: M.Piece, +w: Bool, +b: M.Piece, +v: Bool, +k: U32) -> U32:
  +wk = square(k, 1n)
  +bk = square(k, 7n)
  U32.or(rook_right(a, w, C.choose(w, wk, bk), square(k, 13n)), rook_right(b, v, C.choose(v, wk, bk), square(k, 19n)))

def possible(rights: U32, +p: M.Pairing, +owner: Bool, +k: U32) -> Bool:
  match rights p:
    case 0 _: True{}
    case +r M.Together{a, b}: U32.is_eq(U32.and(r, rights_for(a, owner, b, owner, k)), r)
    case +r M.Apart{a, b}: U32.is_eq(U32.and(r, rights_for(a, owner, b, Bool.not(owner), k)), r)

# Bits 29 and 30 are scratch space for the owner and whether the first man
# has been seen. Scanning an equal split always assigns White to the first slot.
def put_extra(+first: Bool, +white: Bool, +s: U32, +k: U32) -> U32:
  match first:
    case True{}: U32.or(k, U32.or(U32.shln(s, 13n), U32.or(1073741824, C.choose(white, 536870912, 0))))
    case False{}: U32.or(k, U32.shln(s, 19n))

def scan(+b: C.Board, +s: U32, +kind: C.KindOfMan, +equal_split: Bool, +k: U32) -> U32:
  match b:
    case Nil{}: k
    case C.Vacant{} <> t: scan(t, U32.inc(s), kind, equal_split, k)
    case C.Man{True{}, C.King{}} <> t: scan(t, U32.inc(s), kind, equal_split, U32.or(k, U32.shln(s, 1n)))
    case C.Man{False{}, C.King{}} <> t: scan(t, U32.inc(s), kind, equal_split, U32.or(k, U32.shln(s, 7n)))
    case C.Man{+w, +man} <> t:
      first = same(man, kind) && Bool.not(I.bit(k, 1073741824)) && (Bool.not(equal_split) || w)
      scan(t, U32.inc(s), kind, equal_split, put_extra(first, w, s, k))

def equal_split(pair: M.Pairing) -> Bool:
  match pair:
    case M.Apart{a, b}: U32.is_eq(M.piece_id(a), M.piece_id(b))
    case M.Together{_, _}: False{}

def key(+pair: M.Pairing, p: C.Position) -> U32:
  match p:
    case C.Pos{board, w, rights, _, _}:
      scan(board, 0, first_kind(pair), equal_split(pair), U32.or(C.choose(w, 1, 0), U32.shln(U32.and(rights, 15), 25n)))

def owner(k: U32) -> Bool:
  I.bit(k, 536870912)

def address(k: U32) -> U32:
  U32.and(k, 536870911)

# Physically possible nonzero rights fix a king and at least one rook.
# Store the other two squares in an otherwise unused (coincident kings) slot.
def corner(i: Nat) -> U32:
  match i:
    case 0n: 0
    case 1n: 7
    case 2n: 56
    case _: 63

def castle_slot(+k: U32, +r: U32, +i: Nat, +first: Bool) -> U32:
  +tag = U32.or(U32.shl(r), Bool.pick(U32, first, 1, 0))
  other_king = Bool.pick(U32, Nat.is_lt(i, 2n), square(k, 7n), square(k, 1n))
  other_man = Bool.pick(U32, first, square(k, 19n), square(k, 13n))
  U32.or(U32.or(U32.and(k, 1), U32.or(U32.shln(tag, 1n), U32.shln(tag, 7n))),
    U32.or(U32.shln(other_king, 13n), U32.shln(other_man, 19n)))

def reserve(+k: U32, r: U32) -> U32:
  match r:
    case 0: k
    case +rights:
      +i = U32.ctz(rights)
      castle_slot(k, rights, i, U32.is_eq(square(k, 13n), corner(i)))

def slot(+k: U32) -> U32: reserve(k, U32.shrn(k, 25n))

def restore(+k: U32, +tag: U32, +r: U32, +i: Nat) -> U32:
  +white = Nat.is_lt(i, 2n)
  +first = U32.is_ne(U32.and(tag, 1), 0)
  +other_king = square(k, 13n)
  +other_piece = square(k, 19n)
  +rook = corner(i)
  +wk = C.choose(white, 4, other_king)
  +bk = C.choose(white, other_king, 60)
  U32.or(U32.and(k, 1), U32.or(U32.shln(wk, 1n), U32.or(U32.shln(bk, 7n), U32.or(U32.shln(C.choose(first, rook, other_piece), 13n),
    U32.or(U32.shln(C.choose(first, other_piece, rook), 19n), U32.shln(r, 25n))))))

def unpack_slot(reserved: Bool, +k: U32, +tag: U32) -> U32:
  match reserved:
    case False{}: k
    case True{}:
      +r = U32.shr(tag)
      restore(k, tag, r, U32.ctz(r))

def expand_slot(compact: Bool, +k: U32) -> U32:
  match compact:
    case False{}: k
    case True{}:
      +tag = square(k, 1n)
      unpack_slot(U32.is_eq(tag, square(k, 7n)) && U32.is_lt(U32.sub(tag, 2), 30), k, tag)

def store(compact: Bool, k: U32) -> U32:
  match compact:
    case True{}: slot(k)
    case False{}: k

def packed(width: Nat, +raw: U32) -> U32: store(Nat.is_eq(width, 25n), address(raw))
def unpacked(width: Nat, k: U32) -> U32: expand_slot(Nat.is_eq(width, 25n), k)

def full_width(+width: Nat) -> Bool: Nat.is_eq(width, 25n) || Nat.is_eq(width, 29n)

# Preserve square order for identical officers, including the unused half
# of their address space. Both orientations then have identical padding.
def mirrored(sorted: Bool, +k: U32) -> U32:
  +x = square(k, 13n)
  +y = square(k, 19n)
  +a = Reflect.square(x)
  +b = Reflect.square(y)
  +swap = sorted && Bool.xor(U32.is_lt(x, y), U32.is_lt(a, b))
  U32.or(Reflect.kings(k), U32.or(U32.shln(C.choose(swap, b, a), 13n),
    U32.or(U32.shln(C.choose(swap, a, b), 19n), U32.shln(Reflect.rights(U32.shrn(k, 25n)), 25n))))

def reflect(p: M.Pairing, k: U32) -> U32: mirrored(ordered_pair(p), k)

def turn_board(flip: Bool, sorted: Bool, k: U32) -> U32:
  match flip:
    case False{}: k
    case True{}: mirrored(sorted, k)

def orient(flip: Bool, p: M.Pairing, k: U32) -> U32:
  turn_board(flip, ordered_pair(p), k)

def flipped(owner: Bool, width: Nat) -> Bool: Bool.not(owner) && full_width(width)

def physical(+width: Nat, p: M.Pairing, owner: Bool, stored: U32) -> U32:
  orient(flipped(owner, width), p, unpacked(width, stored))

def index(+width: Nat, p: M.Pairing, owner: Bool, raw: U32) -> U32:
  packed(width, orient(flipped(owner, width), p, address(raw)))
