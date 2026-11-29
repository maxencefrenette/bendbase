import Base
import ./MOVE_RULES.bend as Chess

# WDL is always from the viewpoint of the player to move.
type WDL is Data:
  Win{}
  Draw{}
  Loss{}

# N counts every man, including both kings. Chess.Position carries all
# state needed for move legality and the halfmove cutoff.
# Status is determined by chess independently of the table. Mate and stalemate
# use all legal moves. A dead position admits no legal sequence ending in mate.
# Playable includes positions in check with a legal evasion.
type Status is Data:
  Mate{}
  Stalemate{}
  Dead{}
  Playable{}

law status:
  for p: Chess.Position
  Status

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

# value applies to continuations too, including captures into smaller material.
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
  for -at_limit: {(Chess.clock(p) >= 100n : Nat) == True{} : Bool}
  {value(p) == Draw{} : WDL}

law checkmate_loss:
  for +p: Chess.Position
  for -below_limit: {(Chess.clock(p) < 100n : Nat) == True{} : Bool}
  for -mate: {status(p) == Mate{} : Status}
  {value(p) == Loss{} : WDL}

law terminal_draw:
  for +p: Chess.Position
  for -drawn: {status(p) == Stalemate{} : Status} | {status(p) == Dead{} : Status}
  {value(p) == Draw{} : WDL}

law optimal_play:
  for +p: Chess.Position
  for -below_limit: {(Chess.clock(p) < 100n : Nat) == True{} : Bool}
  for -playable: {status(p) == Playable{} : Status}
  {value(p) == best_child(~q => flip(value(q)), moves(p)) : WDL}

# Storage contract. Root(n,p) means a legal supported root with exactly n men.
# Four-man stored roots have neither castling nor en passant rights. Those
# storage restrictions never filter legal moves in continuations.
law Root:
  for n: Nat
  for p: Chess.Position
  Type

law Table:
  Type

law generate:
  for n: Nat
  Table

law probe:
  for t: Table
  for p: Chess.Position
  Maybe<WDL>

law tablebase_correct:
  for +n: Nat
  for +p: Chess.Position
  for -root: Root(n, p)
  {probe(generate(n), p) == Some{value(p)} : Maybe<WDL>}
