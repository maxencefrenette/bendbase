import Base
import ./move_rules.bend as Chess
import ./material.bend as Material

# WDL is always from the viewpoint of the player to move.
type WDL is Data:
  Win{}
  Draw{}
  Loss{}

# One entry per legal move, including all promotions, castling and en passant
# when legal. next is the resulting position with the opponent to move.
# zeroing is true exactly for a capture or pawn move.
law moves:
  for p: Chess.Position
  List<&2, Chess.MoveResult>

def move_of(result: Chess.MoveResult) -> Chess.Move:
  match result:
    case Chess.Played{m, _, _}: m

def for_move(+m: Chess.Move, xs: List<&2, Chess.MoveResult>) -> List<&2, Chess.MoveResult>:
  match xs:
    case Nil{}: []
    case +head <> tail:
      List.filter.put(Chess.MoveResult, head, for_move(m, tail), Chess.same(m, move_of(head)))

# For each candidate move the reference gives either no result or one child.
# Equality enforces legality, completeness, exact state and no duplicates.
law legal_moves_exact:
  for +p: Chess.Position
  for +m: Chess.Move
  {for_move(m, moves(p)) == Chess.reference(p, m) : List<&2, Chess.MoveResult>}

# Optimal-play correctness for value covers supported material, including continuations.
law value:
  for p: Chess.Position
  WDL

def flip(v: WDL) -> WDL:
  match v:
    case Win{}: Loss{}
    case Draw{}: Draw{}
    case Loss{}: Win{}

# Win > Draw > Loss.
def better(a: WDL, b: WDL) -> WDL:
  match a b:
    case Win{} _: Win{}
    case _ Win{}: Win{}
    case Draw{} _: Draw{}
    case _ Draw{}: Draw{}
    case Loss{} Loss{}: Loss{}

def child(m: Chess.MoveResult) -> Chess.Position:
  match m:
    case Chess.Played{_, next, _}: next

def best_child(~score: Chess.Position -> WDL, children: List<&2, Chess.MoveResult>) -> WDL:
  List.foldl(~&2, ~Chess.MoveResult, ~WDL, ~v => m => better(v, score(child(m))), children, Loss{})

# Every position at or past 100 halfmoves is drawn, including a position
# reached by a quiet mating move. At 99, a pawn move or capture resets the
# clock and a quiet move reaches the draw. Repetition is outside this model.
law fifty_move_draw:
  for +p: Chess.Position
  for at_limit: {(Chess.clock(p) >= 100n : Nat) == True{} : Bool}
  {value(p) == Draw{} : WDL}

def in_check(p: Chess.Position) -> Bool:
  match p:
    case Chess.Pos{board, white, _, _, _}: Bool.not(Chess.king_safe(64n, board, white))

def no_moves(xs: List<&2, Chess.MoveResult>) -> Bool:
  List.is_empty(&2, Chess.MoveResult, xs)

law checkmate_loss:
  for +p: Chess.Position
  for below_limit: {(Chess.clock(p) < 100n : Nat) == True{} : Bool}
  for mate: {in_check(p) && no_moves(moves(p)) == True{} : Bool}
  {value(p) == Loss{} : WDL}

law stalemate_draw:
  for +p: Chess.Position
  for stalemate: {Bool.not(in_check(p)) && no_moves(moves(p)) == True{} : Bool}
  {value(p) == Draw{} : WDL}

type TableKind is Data:
  TableKind{has_castling_rights: Bool, white: Material.Army, black: Material.Army}

def has_castling_rights(p: Chess.Position) -> Bool:
  match p:
    case Chess.Pos{_, _, rights, _, _}: U32.is_ne(U32.and(rights, 15), 0)

def table_kind(+p: Chess.Position) -> TableKind:
  +board = Chess.board(p)
  white black = Material.army(board, True{}) Material.army(board, False{})
  TableKind{has_castling_rights(p), white, black}

def supported(kind: TableKind) -> Bool:
  match kind:
    case TableKind{_, white, black}: Material.supported_size(Material.piece_count(white, black))

def admissible(p: Chess.Position) -> Bool:
  match p:
    case Chess.Pos{board, white, _, _, _}: Material.admissible(board, white)

# Both kings count. Castling rights, en passant and the clock carry into play.
def Covered(+p: Chess.Position) -> Type:
  {supported(table_kind(p)) == True{} : Bool} &
  {admissible(p) == True{} : Bool}

law optimal_play:
  for +p: Chess.Position
  for domain: Covered(p)
  for below_limit: {(Chess.clock(p) < 100n : Nat) == True{} : Bool}
  for has_move: {no_moves(moves(p)) == False{} : Bool}
  {value(p) == best_child(~q => flip(value(q)), moves(p)) : WDL}

law Table:
  Data

law generate:
  for kind: TableKind
  Table

law probe:
  for t: Table
  for p: Chess.Position
  Maybe<WDL>

# A right requires the original squares to be occupied, even when the path is blocked.
def valid_right(+board: Chess.Board, rights: U32, +white: Bool, +rook: U32) -> Bool:
  Bool.not(Chess.has_right(rights, rook)) ||
    (Chess.owns(~Chess.is_king, white, Chess.at(board, Chess.choose(white, 4, 60))) &&
     Chess.owns(~Chess.is_rook, white, Chess.at(board, rook)))

# The opponent just advanced two squares. No capturing pawn is required.
def valid_ep(+board: Chess.Board, +white: Bool, +ep: U32) -> Bool:
  +above = (ep + 8 : U32)
  +below = (ep - 8 : U32)
  start = Chess.choose(white, above, below)
  finish = Chess.choose(white, below, above)
  U32.is_eq(ep, 64) ||
    (U32.is_eq(Chess.rank(ep), Chess.choose(white, 5, 2)) &&
     Chess.vacant(Chess.at(board, ep)) &&
     Chess.vacant(Chess.at(board, start)) &&
     Chess.owns(~Chess.is_pawn, Bool.not(white), Chess.at(board, finish)))

def valid_probe_state(p: Chess.Position) -> Bool:
  match p:
    case Chess.Pos{+board, white, +rights, ep, _}:
      (rights < 16 : U32) &&
      valid_right(board, rights, True{}, 0) && valid_right(board, rights, True{}, 7) &&
      valid_right(board, rights, False{}, 56) && valid_right(board, rights, False{}, 63) &&
      valid_ep(board, white, ep)

# These local checks apply only to probes. They do not establish reachability.
law tablebase_correct:
  for +p: Chess.Position
  for domain: Covered(p)
  for zero: {Chess.clock(p) == 0n : Nat}
  for valid: {valid_probe_state(p) == True{} : Bool}
  {probe(generate(table_kind(p)), p) == Some{value(p)} : Maybe<WDL>}

law wrong_castling:
  for +p: Chess.Position
  for white: Material.Army
  for black: Material.Army
  {probe(generate(TableKind{Bool.not(has_castling_rights(p)), white, black}), p) == None{} : Maybe<WDL>}
