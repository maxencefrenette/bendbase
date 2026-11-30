import Base
import ./move_rules.bend as Chess

# Each army also has one implicit king.
type Army is Data:
  Army{pawns: Nat, knights: Nat, bishops: Nat, rooks: Nat, queens: Nat}

def extras(s: Army) -> Nat:
  match s:
    case Army{p, n, b, r, q}: (q + r + b + n + p : Nat)

def piece_count(white: Army, black: Army) -> Nat:
  2n+(extras(white) + extras(black) : Nat)

def supported_size(n: Nat) -> Bool: (n <= 10n : Nat)

def add(k: Chess.KindOfMan, s: Army) -> Army:
  match k s:
    case Chess.Queen{} Army{p, n, b, r, q}: Army{p, n, b, r, 1n+q}
    case Chess.Rook{} Army{p, n, b, r, q}: Army{p, n, b, 1n+r, q}
    case Chess.Bishop{} Army{p, n, b, r, q}: Army{p, n, 1n+b, r, q}
    case Chess.Knight{} Army{p, n, b, r, q}: Army{p, 1n+n, b, r, q}
    case Chess.Pawn{} Army{p, n, b, r, q}: Army{1n+p, n, b, r, q}
    case Chess.King{} s: s

def tally_if(same: Bool, k: Chess.KindOfMan, s: Army) -> Army:
  match same:
    case True{}: add(k, s)
    case False{}: s

def tally(w: Bool, c: Chess.Cell, s: Army) -> Army:
  match c:
    case Chess.Vacant{}: s
    case Chess.Man{color, k}: tally_if(Bool.not(Bool.xor(color, w)), k, s)

def army(board: Chess.Board, +white: Bool) -> Army:
  match board:
    case Nil{}: Army{0n, 0n, 0n, 0n, 0n}
    case cell <> rest: tally(white, cell, army(rest, white))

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
