import Base
import ./move_rules.bend as Chess
import ./material.bend as Material

# WDL is always from the viewpoint of the player to move.
type WDL is Data:
  Win{}
  Draw{}
  Loss{}

# N counts every man, including both kings. Chess.Position carries all
# state needed for move legality and the halfmove cutoff.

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

# Continuations carry the material and legality conditions, at any clock.
def Playable(material: Material.Class, p: Chess.Position) -> Type:
  match p:
    case Chess.Pos{+board, white, _, _, _}:
      {Material.class_of(board) == material : Material.Class} &
      {Material.admissible(board, white) == True{} : Bool}

law optimal_play:
  for +material: Material.Supported
  for +p: Chess.Position
  for domain: Playable(Material.class_for(material), p)
  for -below_limit: {(Chess.clock(p) < 100n : Nat) == True{} : Bool}
  for has_move: {no_moves(moves(p)) == False{} : Bool}
  {value(p) == best_child(~q => flip(value(q)), moves(p)) : WDL}

# One table covers one material class in both color assignments, at any clock.
# The no-rights rule for four men applies only at the stored root.
def Root(+material: Material.Class, p: Chess.Position) -> Type:
  match p:
    case Chess.Pos{+board, white, rights, ep, _}:
      {Material.class_of(board) == material : Material.Class} &
      {Material.admissible(board, white) == True{} : Bool} &
      {Nat.is_ne(Material.piece_count(material), 4n) ||
        (U32.is_eq(rights, 0) && U32.is_eq(ep, 64)) == True{} : Bool}

law Table:
  Type

law generate:
  for material: Material.Supported
  Table

law probe:
  for t: Table
  for p: Chess.Position
  Maybe<WDL>

law tablebase_correct:
  for +material: Material.Supported
  for +p: Chess.Position
  for root: Root(Material.class_for(material), p)
  {probe(generate(material), p) == Some{value(p)} : Maybe<WDL>}
