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

def material_of(p: Chess.Position) -> Material.Class:
  match p:
    case Chess.Pos{board, _, _, _, _}: Material.armies(board)

def admissible(p: Chess.Position) -> Bool:
  match p:
    case Chess.Pos{board, white, _, _, _}: Material.admissible(board, white)

# Both kings count. Castling rights, en passant and the clock carry into play.
def Covered(+p: Chess.Position) -> Type:
  {Material.supported(material_of(p)) == True{} : Bool} &
  {admissible(p) == True{} : Bool}

law optimal_play:
  for +p: Chess.Position
  for domain: Covered(p)
  for below_limit: {(Chess.clock(p) < 100n : Nat) == True{} : Bool}
  for has_move: {no_moves(moves(p)) == False{} : Bool}
  {value(p) == best_child(~q => flip(value(q)), moves(p)) : WDL}

law Table:
  Data

type TableKind is Data:
  WithoutCastling{}
  WithCastling{}

def castling_kind(p: Chess.Position) -> TableKind:
  match p:
    case Chess.Pos{_, _, rights, _, _}:
      Bool.pick(TableKind, U32.is_eq(U32.and(rights, 15), 0), WithoutCastling{}, WithCastling{})

def same_kind(a: TableKind, b: TableKind) -> Bool:
  match a b:
    case WithoutCastling{} WithoutCastling{}: True{}
    case WithCastling{} WithCastling{}: True{}
    case _ _: False{}

law generate_table:
  for material: Material.Class
  for kind: TableKind
  Table

law generate:
  for material: Material.Class
  Table

law ordinary_table:
  for +material: Material.Class
  {generate(material) == generate_table(material, WithoutCastling{}) : Table}

law probe:
  for t: Table
  for p: Chess.Position
  Maybe<WDL>

# En passant is part of the position in either table kind.
law tablebase_correct:
  for +p: Chess.Position
  for +kind: TableKind
  for domain: Covered(p)
  {probe(generate_table(material_of(p), kind), p) ==
    Bool.pick(Maybe<WDL>, same_kind(kind, castling_kind(p)), Some{value(p)}, None{}) : Maybe<WDL>}
