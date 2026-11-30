import Base
import ./move_rules.bend as Chess

# One king per side is implicit. KPPvK is Versus{Army{0n, 0n, 0n, 0n, 2n}, Army{0n, 0n, 0n, 0n, 0n}}
# with Nat counts in queen, rook, bishop, knight, pawn order.
type Side is Data:
  Army{queens: Nat, rooks: Nat, bishops: Nat, knights: Nat, pawns: Nat}

type Class is Data:
  Versus{first: Side, second: Side}

# Material classes covered by the tablebase laws, up to swapping colors.
type Supported is Data:
  KvK{}
  KQvK{}
  KBvK{}
  KNvK{}
  KQQvK{}
  KQRvK{}
  KQBvK{}
  KQNvK{}
  KRRvK{}
  KRBvK{}
  KRNvK{}
  KBBvK{}
  KBNvK{}
  KNNvK{}
  KQvKQ{}
  KQvKR{}
  KQvKB{}
  KQvKN{}
  KRvKR{}
  KRvKB{}
  KRvKN{}
  KBvKB{}
  KBvKN{}
  KNvKN{}
  KQPvK{}
  KRPvK{}
  KBPvK{}
  KNPvK{}
  KPPvK{}
  KQvKP{}
  KRvKP{}
  KBvKP{}
  KNvKP{}
  KPvKP{}

def class_for(material: Supported) -> Class:
  match material:
    case KvK{}:
      +king_only = {Army{0n, 0n, 0n, 0n, 0n} : Side}
      Versus{king_only, king_only}
    case KQvK{}: Versus{Army{1n, 0n, 0n, 0n, 0n}, Army{0n, 0n, 0n, 0n, 0n}}
    case KBvK{}: Versus{Army{0n, 0n, 1n, 0n, 0n}, Army{0n, 0n, 0n, 0n, 0n}}
    case KNvK{}: Versus{Army{0n, 0n, 0n, 1n, 0n}, Army{0n, 0n, 0n, 0n, 0n}}
    case KQQvK{}: Versus{Army{2n, 0n, 0n, 0n, 0n}, Army{0n, 0n, 0n, 0n, 0n}}
    case KQRvK{}: Versus{Army{1n, 1n, 0n, 0n, 0n}, Army{0n, 0n, 0n, 0n, 0n}}
    case KQBvK{}: Versus{Army{1n, 0n, 1n, 0n, 0n}, Army{0n, 0n, 0n, 0n, 0n}}
    case KQNvK{}: Versus{Army{1n, 0n, 0n, 1n, 0n}, Army{0n, 0n, 0n, 0n, 0n}}
    case KRRvK{}: Versus{Army{0n, 2n, 0n, 0n, 0n}, Army{0n, 0n, 0n, 0n, 0n}}
    case KRBvK{}: Versus{Army{0n, 1n, 1n, 0n, 0n}, Army{0n, 0n, 0n, 0n, 0n}}
    case KRNvK{}: Versus{Army{0n, 1n, 0n, 1n, 0n}, Army{0n, 0n, 0n, 0n, 0n}}
    case KBBvK{}: Versus{Army{0n, 0n, 2n, 0n, 0n}, Army{0n, 0n, 0n, 0n, 0n}}
    case KBNvK{}: Versus{Army{0n, 0n, 1n, 1n, 0n}, Army{0n, 0n, 0n, 0n, 0n}}
    case KNNvK{}: Versus{Army{0n, 0n, 0n, 2n, 0n}, Army{0n, 0n, 0n, 0n, 0n}}
    case KQvKQ{}: Versus{Army{1n, 0n, 0n, 0n, 0n}, Army{1n, 0n, 0n, 0n, 0n}}
    case KQvKR{}: Versus{Army{1n, 0n, 0n, 0n, 0n}, Army{0n, 1n, 0n, 0n, 0n}}
    case KQvKB{}: Versus{Army{1n, 0n, 0n, 0n, 0n}, Army{0n, 0n, 1n, 0n, 0n}}
    case KQvKN{}: Versus{Army{1n, 0n, 0n, 0n, 0n}, Army{0n, 0n, 0n, 1n, 0n}}
    case KRvKR{}: Versus{Army{0n, 1n, 0n, 0n, 0n}, Army{0n, 1n, 0n, 0n, 0n}}
    case KRvKB{}: Versus{Army{0n, 1n, 0n, 0n, 0n}, Army{0n, 0n, 1n, 0n, 0n}}
    case KRvKN{}: Versus{Army{0n, 1n, 0n, 0n, 0n}, Army{0n, 0n, 0n, 1n, 0n}}
    case KBvKB{}: Versus{Army{0n, 0n, 1n, 0n, 0n}, Army{0n, 0n, 1n, 0n, 0n}}
    case KBvKN{}: Versus{Army{0n, 0n, 1n, 0n, 0n}, Army{0n, 0n, 0n, 1n, 0n}}
    case KNvKN{}: Versus{Army{0n, 0n, 0n, 1n, 0n}, Army{0n, 0n, 0n, 1n, 0n}}
    case KQPvK{}: Versus{Army{1n, 0n, 0n, 0n, 1n}, Army{0n, 0n, 0n, 0n, 0n}}
    case KRPvK{}: Versus{Army{0n, 1n, 0n, 0n, 1n}, Army{0n, 0n, 0n, 0n, 0n}}
    case KBPvK{}: Versus{Army{0n, 0n, 1n, 0n, 1n}, Army{0n, 0n, 0n, 0n, 0n}}
    case KNPvK{}: Versus{Army{0n, 0n, 0n, 1n, 1n}, Army{0n, 0n, 0n, 0n, 0n}}
    case KPPvK{}: Versus{Army{0n, 0n, 0n, 0n, 2n}, Army{0n, 0n, 0n, 0n, 0n}}
    case KQvKP{}: Versus{Army{1n, 0n, 0n, 0n, 0n}, Army{0n, 0n, 0n, 0n, 1n}}
    case KRvKP{}: Versus{Army{0n, 1n, 0n, 0n, 0n}, Army{0n, 0n, 0n, 0n, 1n}}
    case KBvKP{}: Versus{Army{0n, 0n, 1n, 0n, 0n}, Army{0n, 0n, 0n, 0n, 1n}}
    case KNvKP{}: Versus{Army{0n, 0n, 0n, 1n, 0n}, Army{0n, 0n, 0n, 0n, 1n}}
    case KPvKP{}: Versus{Army{0n, 0n, 0n, 0n, 1n}, Army{0n, 0n, 0n, 0n, 1n}}

def extras(s: Side) -> Nat:
  match s:
    case Army{q, r, b, n, p}: (q + r + b + n + p : Nat)

def piece_count(c: Class) -> Nat:
  match c:
    case Versus{a, b}: 2n+(extras(a) + extras(b) : Nat)

# Put the longer army first, breaking ties by piece counts in Q, R, B, N, P order.
def then_cmp(c: Cmp, later: Cmp) -> Cmp:
  match c:
    case EQ{}: later
    case x: x

def ranks(s: Side) -> List<&2, Nat>:
  match s:
    case Army{+q, +r, +b, +n, +p}: [(q + r + b + n + p : Nat), q, r, b, n, p]

def compare_ranks(xs: List<&2, Nat>, ys: List<&2, Nat>) -> Cmp:
  match xs ys:
    case Nil{} Nil{}: EQ{}
    case Nil{} _: LT{}
    case _ Nil{}: GT{}
    case x <> xt y <> yt: then_cmp(Nat.cmp(x, y), compare_ranks(xt, yt))

def order(a: Side, b: Side) -> Cmp:
  compare_ranks(ranks(a), ranks(b))

# A selector for all distinct classes of a size, counting both kings.
def of_size(n: Nat, c: Class) -> Bool:
  match c:
    case Versus{+a, +b}:
      Cmp.is_ge(order(a, b)) && Nat.is_eq(piece_count(Versus{a, b}), n)

def add(k: Chess.KindOfMan, s: Side) -> Side:
  match k s:
    case Chess.Queen{} Army{q, r, b, n, p}: Army{1n+q, r, b, n, p}
    case Chess.Rook{} Army{q, r, b, n, p}: Army{q, 1n+r, b, n, p}
    case Chess.Bishop{} Army{q, r, b, n, p}: Army{q, r, 1n+b, n, p}
    case Chess.Knight{} Army{q, r, b, n, p}: Army{q, r, b, 1n+n, p}
    case Chess.Pawn{} Army{q, r, b, n, p}: Army{q, r, b, n, 1n+p}
    case Chess.King{} s: s

def tally_if(same: Bool, k: Chess.KindOfMan, s: Side) -> Side:
  match same:
    case True{}: add(k, s)
    case False{}: s

def tally(w: Bool, c: Chess.Cell, s: Side) -> Side:
  match c:
    case Chess.Vacant{}: s
    case Chess.Man{color, k}: tally_if(Bool.not(Bool.xor(color, w)), k, s)

def army(board: Chess.Board, +white: Bool) -> Side:
  match board:
    case Nil{}: Army{0n, 0n, 0n, 0n, 0n}
    case cell <> rest: tally(white, cell, army(rest, white))

def orient(swap: Bool, a: Side, b: Side) -> Class:
  match swap:
    case True{}: Versus{b, a}
    case False{}: Versus{a, b}

def class_of(+board: Chess.Board) -> Class:
  +white = army(board, True{})
  +black = army(board, False{})
  orient(Cmp.is_lt(order(white, black)), white, black)

# Local root admissibility: 64 squares, both kings, no back-rank pawns,
# and the king of the side that just moved is safe. Play may start in check.
def king_count(+white: Bool, board: Chess.Board) -> Nat:
  match board:
    case Nil{}: 0n
    case cell <> tail:
      Nat.add(U32.to_nat(Bool.to_u32(Chess.owns(~Chess.is_king, white, cell))), king_count(white, tail))

def pawn_ranks(board: Chess.Board, +square: U32) -> Bool:
  match board:
    case Nil{}: True{}
    case Chess.Man{_, Chess.Pawn{}} <> tail:
      (square >= 8 : U32) && (square < 56 : U32) && pawn_ranks(tail, (square + 1 : U32))
    case _ <> tail: pawn_ranks(tail, (square + 1 : U32))

def admissible(+board: Chess.Board, white: Bool) -> Bool:
  Nat.is_eq(List.length(&2, Chess.Cell, board), 64n) &&
    Nat.is_eq(king_count(True{}, board), 1n) && Nat.is_eq(king_count(False{}, board), 1n) &&
    pawn_ranks(board, 0) && Chess.king_safe(64n, board, Bool.not(white))
