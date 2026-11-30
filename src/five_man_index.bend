import Base
import ./table_address.bend as Addr
import ../laws/material.bend as Material
import ./material_class.bend as M
import ../laws/move_rules.bend as C
import ./four_man_material.bend as A
import ./four_man_index.bend as FourMan
import ./pawn_index.bend as Pawn

# Identical officers are ranked as unordered sets of squares. For the
# supported counts, even the intermediate products fit the native Nat.
def binomial(n: Nat, +s: Nat) -> Nat:
  match n:
    case 0n: 1n
    case 1n: s
    case 1n++j: Nat.div(Nat.mul(s, binomial(j, Nat.sub(s, 1n))), 1n+j)

def bit_length(fuel: Nat, value: Nat) -> Nat:
  match fuel value:
    case 0n _: 0n
    case _ 0n: 0n
    case 1n+j 1n+v: 1n+bit_length(j, Nat.div(1n+v, 2n))

type Group is Data:
  Group{white: Bool, piece: A.Piece, count: Nat, radix: Nat, choices: Nat}

def Groups() -> Data: List<&2, Group>

def group(n: Nat, w: Bool, x: A.Piece, tail: Groups) -> Groups:
  match n:
    case 0n: tail
    case 1n++j:
      +choices = binomial(1n+j, 64n)
      radix = Nat.pow(2n, bit_length(48n, Nat.sub(choices, 1n)))
      Group{w, x, 1n+j, radix, choices} <> tail

def army(s: Material.Army, +w: Bool, tail: Groups) -> Groups:
  match s:
    case Material.Army{_, n, b, r, q}:
      group(q, w, A.Queen{}, group(r, w, A.Rook{}, group(b, w, A.Bishop{}, group(n, w, A.Knight{}, tail))))

def groups(c: M.Class, +first_white: Bool) -> Groups:
  match c:
    case M.Versus{a, b}: army(a, first_white, army(b, Bool.not(first_white), []))

def group_bits(gs: Groups) -> Nat:
  match gs:
    case Nil{}: 0n
    case Group{_, _, _, radix, _} <> rest: Nat.add(bit_length(48n, Nat.sub(radix, 1n)), group_bits(rest))

# The turn and kings take thirteen bits. Promotions may make every other
# man a distinct officer, even when the starting material is all pawns.
def width(gs: Groups) -> Nat: 13n+group_bits(gs)
def max_width(c: M.Class) -> Nat: 13n+Nat.mul(Nat.sub(M.piece_count(c), 2n), 6n)

type Officer is Data:
  At{white: Bool, kind: C.KindOfMan, square: U32}

def Officers() -> Data: List<&2, Officer>

# For increasing squares s1 < ... < sm, the rank is the sum of C(si,i).
def rank_term(on: Bool, ordinal: Nat, s: U32) -> Nat:
  match on:
    case True{}: binomial(ordinal, U32.to_nat(s))
    case False{}: 0n

def rank(xs: Officers, +w: Bool, +kind: C.KindOfMan, +next: Nat, code: Nat) -> Nat:
  match xs:
    case Nil{}: code
    case At{v, k, s} <> rest:
      +on = Bool.not(Bool.xor(w, v)) && FourMan.same(kind, k)
      rank(rest, w, kind, Nat.add(next, U32.to_nat(Bool.to_u32(on))), Nat.add(code, rank_term(on, next, s)))

def pack(gs: Groups, +xs: Officers) -> Nat:
  match gs:
    case Nil{}: 0n
    case Group{w, x, _, radix, _} <> rest:
      Nat.add(rank(xs, w, A.kind(x), 1n, 0n), Nat.mul(pack(rest, xs), radix))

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

def packed(gs: Groups, w: Bool, xs: Squares) -> Addr.Key:
  match xs:
    case Squares{kings, extras}: Addr.board(U32.or(kings, C.choose(w, 1, 0)), pack(gs, extras))

def key(gs: Groups, p: C.Position) -> Addr.Key:
  match p:
    case C.Pos{b, w, _, _, _}: packed(gs, w, scan(b, 0))

# Recover the largest square whose binomial coefficient fits the rank.
def highest(steps: Nat, +n: Nat, +code: Nat, +bit: U32, +lo: U32) -> U32:
  match steps:
    case 0n: lo
    case 1n+j:
      +candidate = U32.or(lo, bit)
      highest(j, n, code, U32.shr(bit), C.choose(Nat.is_le(binomial(n, U32.to_nat(candidate)), code), candidate, lo))

def unpack(n: Nat, +w: Bool, +k: C.KindOfMan, +code: Nat, rest: Officers) -> Officers:
  match n:
    case 0n: rest
    case 1n: At{w, k, U32.from_nat(code)} <> rest
    case 1n++j:
      +s = highest(6n, 1n+j, code, 32, 0)
      unpack(j, w, k, Nat.sub(code, binomial(1n+j, U32.to_nat(s))), At{w, k, s} <> rest)

def officers(gs: Groups, +code: Nat) -> Officers:
  match gs:
    case Nil{}: []
    case Group{w, x, n, +radix, _} <> rest:
      unpack(n, w, A.kind(x), Nat.mod(code, radix), officers(rest, Nat.div(code, radix)))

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

def extras(gs: Groups, ps: Pawns, b: C.Board, k: Addr.Key) -> C.Board:
  place(with_pawns(ps, officers(gs, Addr.officers(k))), b)

def clear(xs: Officers, +s: U32) -> Bool:
  match xs:
    case Nil{}: True{}
    case At{_, _, d} <> rest: U32.is_ne(s, d) && clear(rest, s)

def separate(xs: Officers, +wk: U32, +bk: U32) -> Bool:
  match xs:
    case Nil{}: True{}
    case At{_, _, +s} <> +rest:
      U32.is_ne(wk, s) && U32.is_ne(bk, s) && clear(rest, s) && separate(rest, wk, bk)

def valid_digits(gs: Groups, +code: Nat) -> Bool:
  match gs:
    case Nil{}: True{}
    case Group{_, _, _, +radix, choices} <> rest:
      Nat.is_lt(Nat.mod(code, radix), choices) && valid_digits(rest, Nat.div(code, radix))

def kings_apart(+k: U32) -> Bool:
  +w = FourMan.square(k, 1n)
  +b = FourMan.square(k, 7n)
  U32.is_gt(C.delta(C.file(w), C.file(b)), 1) || U32.is_gt(C.delta(C.rank(w), C.rank(b)), 1)

def distinct(+gs: Groups, +ps: Pawns, +k: Addr.Key) -> Bool:
  +r = Addr.officers(k)
  +kings = Addr.low(k)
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
  +rank = U32.from_nat((U32.to_nat(a) + binomial(2n, 1n+U32.to_nat(b)) + binomial(3n, 2n+U32.to_nat(c)) + binomial(4n, 3n+U32.to_nat(d)) : Nat))
  U32.or(8192, U32.or(U32.and(rank, 8191), U32.shln(U32.shrn(rank, 13n), 16n)))

# Six-man slices use the top five bits for the ordinary plane or the
# sixteen possible en passant squares on ranks three and six.
def ep_code(rank: U32, file: U32) -> U32:
  match rank:
    case 2: U32.inc(file)
    case 5: U32.add(9, file)
    case 8: C.choose(U32.is_eq(file, 0), 0, 31)
    case _: 31

# Preserve the packed directory keys for three and four non-kings. Larger
# slices use bit 12 as a tag with bits 13..15 clear, disjoint from those
# layouts and from the single-piece, pair and fixed-pawn directories.
type Slice is Data:
  Fixed{id: U32}
  Triple{id: U32}
  Quad{id: U32}
  Ranked{lo: U32, hi: U32}
  Outside{}

def plane_key(slice: Slice, +ep: U32) -> Addr.Key:
  match slice:
    case Fixed{id}: Addr.small(U32.or(id, U32.shln(ep, 16n)))
    case Triple{id}: Addr.small(U32.or(id, U32.shln(ep, 23n)))
    case Quad{id}: Addr.small(U32.or(id, U32.shln(ep_code(C.rank(ep), C.file(ep)), 27n)))
    case Ranked{lo, hi}: Addr.Words{lo, U32.or(hi, U32.shln(ep_code(C.rank(ep), C.file(ep)), 11n)), 0}
    case Outside{}: Addr.small(16777215)

def directory_width(slice: Slice) -> Nat:
  match slice:
    case Fixed{_}: 24n
    case Triple{_}: 30n
    case Quad{_}: 32n
    case _: 48n

def tokens(gs: Groups, ps: Pawns) -> List<&2, U32>:
  match gs:
    case Nil{}: ps
    case Group{w, x, n, _, _} <> rest:
      List.append(&2, U32, List.replicate(U32, n, Pawn.officer_id(w, x)), tokens(rest, ps))

# Map eight colored officers and 96 colored pawn squares onto 0..103.
# Adding the ordinal to each sorted token turns repetitions into a strict
# combination. The sum of C(104+j-1,j) for j < n is C(104+n-1,n-1).
def token_rank(xs: List<&2, U32>, +ordinal: Nat, acc: Nat) -> Nat:
  match xs:
    case Nil{}: acc
    case +x <> rest:
      dense = U32.to_nat(C.choose(U32.is_ge(x, 64), U32.sub(x, 16), x))
      token_rank(rest, 1n+ordinal, Nat.add(acc, binomial(1n+ordinal, Nat.add(ordinal, dense))))

def ranked_slice(supported: Bool, n: Nat, xs: List<&2, U32>) -> Slice:
  match supported n:
    case True{} 5n+j:
      +previous = {4n+j : Nat}
      +rank = token_rank(List.sort(~U32, ~U32.is_le, xs), 0n, binomial(previous, Nat.add(previous, 104n)))
      # C(112,8) multisets including all shorter lengths fit in 39 bits.
      # The low word holds 28 rank bits around the four-bit layout tag.
      # The high word holds the remaining eleven, then five en passant bits.
      +word = U32.from_nat(rank)
      tagged = U32.or(4096, U32.and(word, 4095))
      lo = U32.or(tagged, U32.shln(U32.shrn(word, 12n), 16n))
      Ranked{lo, U32.from_nat(Nat.div(rank, U32.to_nat(268435456)))}
    case _ _: Outside{}

def slice_id(+xs: List<&2, U32>) -> Slice:
  match xs:
    case x <> y <> z <> Nil{}: Triple{triple_id(x, y, z)}
    case x <> y <> z <> w <> Nil{}: Quad{quad_id(x, y, z, w)}
    case +other:
      +n = List.length(&2, U32, other)
      ranked_slice(Material.supported_size(2n+n), n, other)
