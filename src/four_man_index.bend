import Base
import ../laws/move_rules.bend as C
import ./four_man_material.bend as M
import ./three_man_index.bend as I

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

def used(pair: M.Pairing, +k: U32) -> Bool:
  match pair:
    case M.Together{a, b}: distinct(k) && (Bool.not(same(M.kind(a), M.kind(b))) || U32.is_lt(square(k, 13n), square(k, 19n)))
    case M.Apart{_, _}: distinct(k)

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
    case M.Apart{a, b}: same(M.kind(a), M.kind(b))
    case M.Together{_, _}: False{}

def key(+pair: M.Pairing, p: C.Position) -> U32:
  match p:
    case C.Pos{board, w, rights, _, _}:
      scan(board, 0, first_kind(pair), equal_split(pair), U32.or(C.choose(w, 1, 0), U32.shln(U32.and(rights, 15), 25n)))

def owner(k: U32) -> Bool:
  I.bit(k, 536870912)

def address(k: U32) -> U32:
  U32.and(k, 536870911)
