import Base
import ../laws/material.bend as M
import ../laws/move_rules.bend as C
import ./four_man_material.bend as A
import ./four_man_index.bend as FourMan
import ./pawn_index.bend as Pawn

# Five- and six-man tables group identical officers of one color. Their
# squares form an unordered subset of the board with a single rank.
type Count is Data:
  One{}
  Two{}
  Three{}
  Four{}

type Group is Data:
  Group{white: Bool, piece: A.Piece, count: Count}

def Groups() -> Data: List<&2, Group>

def group(n: Nat, w: Bool, x: A.Piece, tail: Groups) -> Groups:
  match n:
    case 0n: tail
    case 1n+0n: Group{w, x, One{}} <> tail
    case 2n+0n: Group{w, x, Two{}} <> tail
    case 3n+0n: Group{w, x, Three{}} <> tail
    case 4n+_: Group{w, x, Four{}} <> tail

def army(s: M.Side, +w: Bool, tail: Groups) -> Groups:
  match s:
    case M.Army{q, r, b, n, _}:
      group(q, w, A.Queen{}, group(r, w, A.Rook{}, group(b, w, A.Bishop{}, group(n, w, A.Knight{}, tail))))

def groups(c: M.Class, +first_white: Bool) -> Groups:
  match c:
    case M.Versus{a, b}: army(a, first_white, army(b, Bool.not(first_white), []))

def bits(n: Count) -> Nat:
  match n:
    case One{}: 6n
    case Two{}: 11n
    case Three{}: 16n
    case Four{}: 20n

def group_bits(gs: Groups) -> Nat:
  match gs:
    case Nil{}: 0n
    case Group{_, _, n} <> rest: Nat.add(bits(n), group_bits(rest))

# The low thirteen bits contain the turn and both kings.
def width(gs: Groups) -> Nat: 13n+group_bits(gs)

# A promotion can turn every non-king into a distinct mobile officer.
def max_width(c: M.Class) -> Nat: 13n+Nat.mul(Nat.sub(M.piece_count(c), 2n), 6n)

def choose2(+s: U32) -> U32: (s * (s - 1) / 2 : U32)
def choose3(+s: U32) -> U32: (s * (s - 1) * (s - 2) / 6 : U32)
def choose4(+s: U32) -> U32: (s * (s - 1) * (s - 2) * (s - 3) / 24 : U32)

def combinations(n: Count, s: U32) -> U32:
  match n:
    case One{}: s
    case Two{}: choose2(s)
    case Three{}: choose3(s)
    case Four{}: choose4(s)

type Officer is Data:
  At{white: Bool, kind: C.KindOfMan, square: U32}

def Officers() -> Data: List<&2, Officer>

# For increasing squares s1 < ... < sm, the rank is the sum of C(si,i).
def rank_next(on: Bool, ordinal: Count) -> Count:
  match on ordinal:
    case False{} n: n
    case True{} One{}: Two{}
    case True{} Two{}: Three{}
    case True{} _: Four{}

def rank(xs: Officers, +w: Bool, +kind: C.KindOfMan, +next: Count, code: U32) -> U32:
  match xs:
    case Nil{}: code
    case At{v, k, s} <> rest:
      +on = Bool.not(Bool.xor(w, v)) && FourMan.same(kind, k)
      rank(rest, w, kind, rank_next(on, next), U32.add(code, C.choose(on, combinations(next, s), 0)))

def pack(gs: Groups, +xs: Officers) -> U32:
  match gs:
    case Nil{}: 0
    case Group{w, x, n} <> rest:
      U32.or(rank(xs, w, A.kind(x), One{}, 0), U32.shln(pack(rest, xs), bits(n)))

type Squares is Data:
  Squares{kings: U32, extras: Officers}

def add_king(s: U32, xs: Squares) -> Squares:
  match xs:
    case Squares{kings, extras}: Squares{U32.or(kings, s), extras}

def add_officer(x: Officer, xs: Squares) -> Squares:
  match xs:
    case Squares{kings, extras}: Squares{kings, x <> extras}

def scan(b: C.Board, +s: U32) -> Squares:
  match b:
    case Nil{}: Squares{0, []}
    case C.Vacant{} <> rest: scan(rest, U32.inc(s))
    case C.Man{True{}, C.King{}} <> rest: add_king(U32.shln(s, 1n), scan(rest, U32.inc(s)))
    case C.Man{False{}, C.King{}} <> rest: add_king(U32.shln(s, 7n), scan(rest, U32.inc(s)))
    case C.Man{w, k} <> rest: add_officer(At{w, k, s}, scan(rest, U32.inc(s)))

def packed(gs: Groups, w: Bool, xs: Squares) -> Nat:
  match xs:
    case Squares{kings, extras}:
      Nat.add(U32.to_nat(U32.or(kings, C.choose(w, 1, 0))), Nat.mul(U32.to_nat(pack(gs, extras)), 8192n))

def key(gs: Groups, p: C.Position) -> Nat:
  match p:
    case C.Pos{b, w, _, _, _}: packed(gs, w, scan(b, 0))

# Recover the largest board square whose binomial coefficient fits the rank.
def highest(steps: Nat, +n: Count, +code: U32, +bit: U32, +lo: U32) -> U32:
  match steps:
    case 0n: lo
    case 1n+j:
      +try_square = U32.or(lo, bit)
      highest(j, n, code, U32.shr(bit), C.choose(U32.is_le(combinations(n, try_square), code), try_square, lo))

def two(+w: Bool, +k: C.KindOfMan, +code: U32, rest: Officers) -> Officers:
  +b = highest(6n, Two{}, code, 32, 0)
  At{w, k, U32.sub(code, choose2(b))} <> At{w, k, b} <> rest

def three(+w: Bool, +k: C.KindOfMan, +code: U32, rest: Officers) -> Officers:
  +c = highest(6n, Three{}, code, 32, 0)
  two(w, k, U32.sub(code, choose3(c)), At{w, k, c} <> rest)

def unpack(n: Count, +w: Bool, +k: C.KindOfMan, +code: U32, rest: Officers) -> Officers:
  match n:
    case One{}: At{w, k, code} <> rest
    case Two{}: two(w, k, code, rest)
    case Three{}: three(w, k, code, rest)
    case Four{}:
      +d = highest(6n, Four{}, code, 32, 0)
      three(w, k, U32.sub(code, choose4(d)), At{w, k, d} <> rest)

def digit(+k: U32, width: Nat) -> U32:
  U32.and(k, U32.sub(U32.shln(1, width), 1))

def officers(gs: Groups, +k: U32) -> Officers:
  match gs:
    case Nil{}: []
    case Group{w, x, +n} <> rest:
      +d = bits(n)
      unpack(n, w, A.kind(x), digit(k, d), officers(rest, U32.shrn(k, d)))

def place(xs: Officers, board: C.Board) -> C.Board:
  match xs:
    case Nil{}: board
    case At{w, k, s} <> rest: place(rest, C.put(board, s, C.Man{w, k}))

# Fixed pawns carry their color in bit six. The mobile address still contains
# only the kings, turn and officer groups.
def Pawns() -> Data: List<&2, U32>

def white(id: U32) -> Bool: U32.is_ge(id, 64)
def square(id: U32) -> U32: U32.and(id, 63)

def with_pawns(ps: Pawns, xs: Officers) -> Officers:
  match ps:
    case Nil{}: xs
    case +id <> rest: At{white(id), C.Pawn{}, square(id)} <> with_pawns(rest, xs)

def legal_ranks(ps: Pawns) -> Bool:
  match ps:
    case Nil{}: True{}
    case +id <> rest:
      +s = square(id)
      U32.is_ge(s, 8) && U32.is_lt(s, 56) && legal_ranks(rest)

def extras(gs: Groups, ps: Pawns, b: C.Board, k: Nat) -> C.Board:
  place(with_pawns(ps, officers(gs, U32.from_nat(Nat.div(k, 8192n)))), b)

def clear(xs: Officers, +s: U32) -> Bool:
  match xs:
    case Nil{}: True{}
    case At{_, _, d} <> rest: U32.is_ne(s, d) && clear(rest, s)

def separate(xs: Officers, +wk: U32, +bk: U32) -> Bool:
  match xs:
    case Nil{}: True{}
    case At{_, _, +s} <> +rest:
      U32.is_ne(wk, s) && U32.is_ne(bk, s) && clear(rest, s) && separate(rest, wk, bk)

def valid_digits(gs: Groups, +k: U32) -> Bool:
  match gs:
    case Nil{}: True{}
    case Group{_, _, +n} <> rest:
      +d = bits(n)
      U32.is_lt(digit(k, d), combinations(n, 64)) && valid_digits(rest, U32.shrn(k, d))

def kings_apart(+k: U32) -> Bool:
  +w = FourMan.square(k, 1n)
  +b = FourMan.square(k, 7n)
  U32.is_gt(C.delta(C.file(w), C.file(b)), 1) || U32.is_gt(C.delta(C.rank(w), C.rank(b)), 1)

def distinct(+gs: Groups, +ps: Pawns, +k: Nat) -> Bool:
  +r = U32.from_nat(Nat.div(k, 8192n))
  +kings = U32.from_nat(k)
  kings_apart(kings) && valid_digits(gs, r) && legal_ranks(ps) && separate(with_pawns(ps, officers(gs, r)), FourMan.square(kings, 1n), FourMan.square(kings, 7n))

# Three sorted seven-bit tokens label a slice independently of board order.
# Bits 14 and 15 are both set, a layout tag reserved by the smaller tables.
def triple_id(+x: U32, +y: U32, +z: U32) -> U32:
  +lo = U32.min(x, y)
  +hi = U32.max(x, y)
  +a = U32.min(lo, z)
  +b = U32.max(lo, U32.min(hi, z))
  +c = U32.max(hi, z)
  U32.or(49152, U32.or(a, U32.or(U32.shln(b, 7n), U32.shln(c, 16n))))

# Sort four tokens, allowing repetitions. Adding 0,1,2,3 turns them into
# a strict combination whose rank fits 24 bits even for four white pawns.
# Bit 13 tags this layout while bits 14 and 15 stay clear.
def quad_id(+x: U32, +y: U32, +z: U32, +w: U32) -> U32:
  +lo_xy = U32.min(x, y)
  +hi_xy = U32.max(x, y)
  +lo_zw = U32.min(z, w)
  +hi_zw = U32.max(z, w)
  +mid1 = U32.max(lo_xy, lo_zw)
  +mid2 = U32.min(hi_xy, hi_zw)
  a = U32.min(lo_xy, lo_zw)
  b = U32.min(mid1, mid2)
  c = U32.max(mid1, mid2)
  d = U32.max(hi_xy, hi_zw)
  +rank = (a + choose2(U32.inc(b)) + choose3(U32.add(c, 2)) + choose4(U32.add(d, 3)) : U32)
  U32.or(8192, U32.or(U32.and(rank, 8191), U32.shln(U32.shrn(rank, 13n), 16n)))

# Six-man slices use the top five bits for the ordinary plane or the
# sixteen possible en passant squares on ranks three and six.
def ep_code(rank: U32, file: U32) -> U32:
  match rank:
    case 2: U32.inc(file)
    case 5: U32.add(9, file)
    case 8: C.choose(U32.is_eq(file, 0), 0, 31)
    case _: 31

def is_quad(id: U32) -> Bool: U32.is_eq(U32.and(id, 57344), 8192)

def plane_key(+id: U32, +ep: U32) -> U32:
  U32.or(id, C.choose(is_quad(id), U32.shln(ep_code(C.rank(ep), C.file(ep)), 27n), U32.shln(ep, 23n)))

def directory_width(id: U32) -> Nat:
  U32.to_nat(C.choose(is_quad(id), 32, 30))

def repeat(n: Count, +x: U32, tail: List<&2, U32>) -> List<&2, U32>:
  match n:
    case One{}: x <> tail
    case Two{}: x <> x <> tail
    case Three{}: x <> x <> x <> tail
    case Four{}: x <> x <> x <> x <> tail

def tokens(gs: Groups, ps: Pawns) -> List<&2, U32>:
  match gs:
    case Nil{}: ps
    case Group{w, x, n} <> rest: repeat(n, Pawn.officer_id(w, x), tokens(rest, ps))

def slice_id(xs: List<&2, U32>) -> U32:
  match xs:
    case x <> y <> z <> Nil{}: triple_id(x, y, z)
    case x <> y <> z <> w <> Nil{}: quad_id(x, y, z, w)
    case _: 4294967295
