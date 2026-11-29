import Base

# WDL is always from the viewpoint of the player to move.
type WDL is Data:
  Win{}
  Draw{}
  Loss{}

# These open declarations name the future chess semantics. Position includes
# the board, side to move, castling rights, en passant target and halfmove clock.
# N counts every man on the board, including both kings.
law Position:
  Data

law clock:
  for p: Position
  Nat

# Status is determined by chess independently of the table. Mate and stalemate
# use all legal moves. A dead position admits no legal sequence ending in mate.
# Playable includes positions in check with a legal evasion.
type Status is Data:
  Mate{}
  Stalemate{}
  Dead{}
  Playable{}

law status:
  for p: Position
  Status

# One entry per legal move, including all promotions, castling and en passant
# when legal. next is the resulting position with the opponent to move.
# zeroing is true exactly for a capture or pawn move.
type MoveResult is Data:
  MoveResult{next: Position, zeroing: Bool}

law moves:
  for p: Position
  List<&2, MoveResult>

def next_clock(h: Nat, zeroing: Bool) -> Nat:
  match zeroing:
    case True{}: 0n
    case False{}: 1n+h

def clock_ok(read_clock: Position -> Nat, h: Nat, m: MoveResult) -> Bool:
  match m:
    case MoveResult{p, z}: Nat.is_eq(read_clock(p), next_clock(h, z))

law halfmove_clock:
  for +p: Position
  {List.all(~&2, ~MoveResult, ~m => clock_ok(q => clock(q), clock(p), m), moves(p)) == True{} : Bool}

# value applies to continuations too, including captures into smaller material.
law value:
  for p: Position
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

def child(m: MoveResult) -> Position:
  match m:
    case MoveResult{next, _}: next

def best_child(~score: Position -> WDL, children: List<&2, MoveResult>) -> WDL:
  List.foldl(~&2, ~MoveResult, ~WDL, ~v => m => better(v, score(child(m))), children, Loss{})

# Every position at or past 100 halfmoves is drawn, including a position
# reached by a quiet mating move. At 99, a pawn move or capture resets the
# clock and a quiet move reaches the draw. Repetition is outside this model.
law fifty_move_draw:
  for +p: Position
  for -at_limit: {(clock(p) >= 100n : Nat) == True{} : Bool}
  {value(p) == Draw{} : WDL}

law checkmate_loss:
  for +p: Position
  for -below_limit: {(clock(p) < 100n : Nat) == True{} : Bool}
  for -mate: {status(p) == Mate{} : Status}
  {value(p) == Loss{} : WDL}

law terminal_draw:
  for +p: Position
  for -drawn: {status(p) == Stalemate{} : Status} | {status(p) == Dead{} : Status}
  {value(p) == Draw{} : WDL}

law optimal_play:
  for +p: Position
  for -below_limit: {(clock(p) < 100n : Nat) == True{} : Bool}
  for -playable: {status(p) == Playable{} : Status}
  {value(p) == best_child(~q => flip(value(q)), moves(p)) : WDL}

# Storage contract. Root(n,p) means a legal supported root with exactly n men.
# Four-man stored roots have neither castling nor en passant rights. Those
# storage restrictions never filter legal moves in continuations.
law Root:
  for n: Nat
  for p: Position
  Type

law Table:
  Type

law generate:
  for n: Nat
  Table

law probe:
  for t: Table
  for p: Position
  Maybe<WDL>

law tablebase_correct:
  for +n: Nat
  for +p: Position
  for -root: Root(n, p)
  {probe(generate(n), p) == Some{value(p)} : Maybe<WDL>}
