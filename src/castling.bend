import Base
import ../laws/move_rules.bend as C

def width(castling: Bool, ordinary: Nat) -> Nat:
  match castling:
    case False{}: ordinary
    case True{}: 4n+ordinary

# Each right requires the original rook and king on their home squares.
def side(+board: C.Board, +white: Bool, +rights: U32, king: U32, queen_rook: U32, king_rook: U32) -> Bool:
  U32.is_eq(rights, 0) ||
    (C.owns(~C.is_king, white, C.at(board, king)) &&
     (U32.is_eq(U32.and(rights, 1), 0) || C.owns(~C.is_rook, white, C.at(board, queen_rook))) &&
     (U32.is_eq(U32.and(rights, 2), 0) || C.owns(~C.is_rook, white, C.at(board, king_rook))))

def checked(none: Bool, +r: U32, +board: C.Board) -> Bool:
  match none:
    case True{}: True{}
    case False{}: side(board, True{}, U32.and(r, 3), 4, 0, 7) && side(board, False{}, U32.shrn(r, 2n), 60, 56, 63)

def on_board(+rights: U32, board: C.Board) -> Bool: checked(U32.is_eq(rights, 0), rights, board)

def consistent(p: C.Position) -> Bool:
  match p:
    case C.Pos{b, _, r, _, _}: on_board(r, b)

def rights(p: C.Position) -> U32:
  match p:
    case C.Pos{_, _, r, _, _}: r
