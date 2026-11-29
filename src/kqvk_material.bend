import Base
import ../laws/material.bend as M
import ../laws/move_rules.bend as C
import ./bare_board.bend as B
import ./kvk_move.bend as Move
import ./king_safety.bend as K

def queen_army() -> M.Side: M.Army{1n, 0n, 0n, 0n, 0n}

# The owner is the color of the only extra man. Removing its square
# leaves a board containing only kings and empty squares.
def OneQueen(+board: C.Board, +owner: Bool) -> Data:
  match board:
    case Nil{}: Empty
    case C.Vacant{} <> rest: OneQueen(rest, owner)
    case C.Man{_, C.King{}} <> rest: OneQueen(rest, owner)
    case C.Man{color, C.Queen{}} <> rest:
      Sigma<&2, &2, {color == owner : Bool}, _ => B.Bare(rest)>
    case _ <> _: Empty

def remove_queen(s: M.Side) -> M.Side:
  match s:
    case M.Army{1n+q, r, b, n, p}: M.Army{q, r, b, n, p}
    case other: other

def before_queen(+s: M.Side, eq: {M.add(C.Queen{}, s) == queen_army() : M.Side}) -> {s == B.empty_army() : M.Side}:
  match s:
    case M.Army{+q, +r, +b, +n, +p}:
      Equal.cong(M.Side, M.Side, remove_queen, M.add(C.Queen{}, M.Army{q, r, b, n, p}), queen_army(), eq)

def wrong_extra(+k: C.KindOfMan, +s: M.Side, eq: {s == queen_army() : M.Side}, has: B.Positive(B.count_kind(k, s))) ->
    B.Positive(B.count_kind(k, queen_army())):
  %eq : B.Positive(B.count_kind(k, _))
  has

def bare_sides(+board: C.Board, +owner: Bool, strong: {M.army(board, owner) == B.empty_army() : M.Side},
               weak: {M.army(board, Bool.not(owner)) == B.empty_army() : M.Side}) -> B.Bare(board):
  match owner:
    case True{}: B.from_counts(board, strong, weak)
    case False{}: B.from_counts(board, weak, strong)

def NonKing(k: C.KindOfMan) -> Type:
  match k:
    case C.King{}: Empty
    case _: Unit

def add_positive(+k: C.KindOfMan, +s: M.Side, nonking: NonKing(k)) -> B.Positive(B.count_kind(k, M.add(k, s))):
  match k s:
    case C.King{} _: nonking
    case C.Queen{} M.Army{_, _, _, _, _}: Unit{}
    case C.Rook{} M.Army{_, _, _, _, _}: Unit{}
    case C.Bishop{} M.Army{_, _, _, _, _}: Unit{}
    case C.Knight{} M.Army{_, _, _, _, _}: Unit{}
    case C.Pawn{} M.Army{_, _, _, _, _}: Unit{}

def strong_piece(+rest: C.Board, +owner: Bool, +k: C.KindOfMan,
                 strong: {M.add(k, M.army(rest, owner)) == queen_army() : M.Side},
                 weak: {M.army(rest, Bool.not(owner)) == B.empty_army() : M.Side},
                 recurse: {M.army(rest, owner) == queen_army() : M.Side} -> OneQueen(rest, owner)) ->
    OneQueen(C.Man{owner, k} <> rest, owner):
  match k:
    case C.King{}: recurse(strong)
    case C.Queen{}: ({==}, bare_sides(rest, owner, before_queen(M.army(rest, owner), strong), weak))
    case C.Rook{}:
      +army = M.army(rest, owner)
      wrong_extra(C.Rook{}, M.add(C.Rook{}, army), strong, add_positive(C.Rook{}, army, Unit{}))
    case C.Bishop{}:
      +army = M.army(rest, owner)
      wrong_extra(C.Bishop{}, M.add(C.Bishop{}, army), strong, add_positive(C.Bishop{}, army, Unit{}))
    case C.Knight{}:
      +army = M.army(rest, owner)
      wrong_extra(C.Knight{}, M.add(C.Knight{}, army), strong, add_positive(C.Knight{}, army, Unit{}))
    case C.Pawn{}:
      +army = M.army(rest, owner)
      wrong_extra(C.Pawn{}, M.add(C.Pawn{}, army), strong, add_positive(C.Pawn{}, army, Unit{}))

def weak_piece(+rest: C.Board, +owner: Bool, +color: Bool, +k: C.KindOfMan,
               weak: {M.add(k, M.army(rest, color)) == B.empty_army() : M.Side},
               recurse: {M.army(rest, color) == B.empty_army() : M.Side} -> OneQueen(rest, owner)) ->
    OneQueen(C.Man{color, k} <> rest, owner):
  B.unpack(B.BareKind(k), {M.army(rest, color) == B.empty_army() : M.Side}, OneQueen(C.Man{color, k} <> rest, owner),
    B.undo_add(k, M.army(rest, color), weak), king => tail =>
      %Equal.sym(C.KindOfMan, k, C.King{}, B.king_id(k, king)) : OneQueen(C.Man{color, _} <> rest, owner)
      recurse(tail))

def from_armies(+board: C.Board, +owner: Bool,
                strong: {M.army(board, owner) == queen_army() : M.Side},
                +weak: {M.army(board, Bool.not(owner)) == B.empty_army() : M.Side}) -> OneQueen(board, owner):
  match board:
    case Nil{}: B.impossible_army(C.Queen{}, queen_army(), Equal.sym(M.Side, B.empty_army(), queen_army(), strong), Unit{})
    case C.Vacant{} <> +rest: from_armies(rest, owner, strong, weak)
    case C.Man{True{}, +k} <> +rest:
      match owner:
        case True{}: strong_piece(rest, True{}, k, strong, weak, tail => from_armies(rest, True{}, tail, weak))
        case False{}: weak_piece(rest, False{}, True{}, k, weak, tail => from_armies(rest, False{}, strong, tail))
    case C.Man{False{}, +k} <> +rest:
      match owner:
        case True{}: weak_piece(rest, True{}, False{}, k, weak, tail => from_armies(rest, True{}, strong, tail))
        case False{}: strong_piece(rest, False{}, k, strong, weak, tail => from_armies(rest, False{}, tail, weak))

def Sides(+board: C.Board) -> Data:
  Sigma<&2, &2, Bool, owner => OneQueen(board, owner)>

def Armies(c: M.Class) -> Type:
  match c:
    case M.Versus{a, b}: {a == queen_army() : M.Side} & {b == B.empty_army() : M.Side}

def classified(+c: M.Class, e: {M.class_for(M.KQvK{}) == c : M.Class}) -> Armies(c):
  %e : Armies(_)
  ({==}, {==})

def unorient(+board: C.Board, +swap: Bool, pair: Armies(M.orient(swap, M.army(board, True{}), M.army(board, False{})))) -> Sides(board):
  match swap:
    case False{}:
      (q, k) = pair
      (True{}, from_armies(board, True{}, q, k))
    case True{}:
      (q, k) = pair
      (False{}, from_armies(board, False{}, q, k))

def from_class(+board: C.Board, e: {M.class_of(board) == M.class_for(M.KQvK{}) : M.Class}) -> Sides(board):
  unorient(board, Cmp.is_lt(M.order(M.army(board, True{}), M.army(board, False{}))),
    classified(M.class_of(board), Equal.sym(M.Class, M.class_of(board), M.class_for(M.KQvK{}), e)))

def allowed(owner: Bool, cell: C.Cell) -> Data:
  match cell:
    case C.Vacant{}: Unit
    case C.Man{_, C.King{}}: Unit
    case C.Man{color, C.Queen{}}: {color == owner : Bool}
    case _: Empty

def from_bare(+owner: Bool, +c: C.Cell, bare: B.BareCell(c)) -> allowed(owner, c):
  match c:
    case C.Vacant{}: Unit{}
    case C.Man{+color, +k}:
      %Equal.sym(C.KindOfMan, k, C.King{}, B.king_id(k, bare)) : allowed(owner, C.Man{color, _})
      Unit{}

def lookup(+board: C.Board, +i: Nat, +owner: Bool, pieces: OneQueen(board, owner)) ->
    allowed(owner, C.get_cell(List.get(&2, C.Cell, board, i))):
  match board:
    case Nil{}: Unit{}
    case C.Vacant{} <> +rest:
      match i:
        case 0n: Unit{}
        case 1n+j: lookup(rest, j, owner, pieces)
    case C.Man{_, C.King{}} <> +rest:
      match i:
        case 0n: Unit{}
        case 1n+j: lookup(rest, j, owner, pieces)
    case C.Man{_, C.Queen{}} <> +rest:
      match i:
        case 0n:
          (color, _) = pieces
          color
        case 1n++j:
          (_, bare) = pieces
          from_bare(owner, C.get_cell(List.get(&2, C.Cell, rest, j)), B.lookup(rest, j, bare))
    case C.Man{_, C.Pawn{}} <> _: Empty.absurd(allowed(owner, C.get_cell(List.get(&2, C.Cell, board, i))), pieces)
    case C.Man{_, C.Rook{}} <> _: Empty.absurd(allowed(owner, C.get_cell(List.get(&2, C.Cell, board, i))), pieces)
    case C.Man{_, C.Knight{}} <> _: Empty.absurd(allowed(owner, C.get_cell(List.get(&2, C.Cell, board, i))), pieces)
    case C.Man{_, C.Bishop{}} <> _: Empty.absurd(allowed(owner, C.get_cell(List.get(&2, C.Cell, board, i))), pieces)

def queen(c: C.Cell) -> Bool:
  match c:
    case C.Man{_, C.Queen{}}: True{}
    case _: False{}

def has_queen(board: C.Board) -> Bool:
  match board:
    case Nil{}: False{}
    case c <> t: queen(c) || has_queen(t)

def bare_cell(+c: C.Cell, b: B.BareCell(c)) -> {queen(c) == False{} : Bool}:
  match c:
    case C.Vacant{}: {==}
    case C.Man{+color, +k}:
      %Equal.sym(C.KindOfMan, k, C.King{}, B.king_id(k, b)) : {queen(C.Man{color, _}) == False{} : Bool}
      {==}

def bare_free(+board: C.Board, bare: B.Bare(board)) -> {has_queen(board) == False{} : Bool}:
  match board:
    case Nil{}: {==}
    case +c <> +t:
      (head, tail) = bare
      B.or_false(queen(c), has_queen(t), bare_cell(c, head), bare_free(t, tail))

# Deleting a queen makes the remaining board bare, even if another
# square is cleared first to lift the moving king.
def erase_target(+board: C.Board, +i: Nat, +owner: Bool, pieces: OneQueen(board, owner),
                 found: {queen(C.get_cell(List.get(&2, C.Cell, board, i))) == True{} : Bool}) ->
    B.Bare(List.set(&2, C.Cell, board, i, C.Vacant{})):
  match board:
    case Nil{}: Unit{}
    case C.Vacant{} <> +t:
      match i:
        case 0n: Empty.absurd(B.Bare(C.Vacant{} <> t), Move.absurd_bool(found))
        case 1n++j: (Unit{}, erase_target(t, j, owner, pieces, found))
    case C.Man{+color, C.King{}} <> +t:
      match i:
        case 0n: Empty.absurd(B.Bare(C.Vacant{} <> t), Move.absurd_bool(found))
        case 1n++j: (Unit{}, erase_target(t, j, owner, pieces, found))
    case C.Man{+color, C.Queen{}} <> +t:
      match i:
        case 0n:
          (_, bare) = pieces
          (Unit{}, bare)
        case 1n++j:
          (_, bare) = pieces
          +c = C.get_cell(List.get(&2, C.Cell, t, j))
          bad = Equal.trans(Bool, False{}, queen(c), True{}, Equal.sym(Bool, queen(c), False{}, bare_cell(c, B.lookup(t, j, bare))), found)
          Empty.absurd(B.Bare(C.Man{color, C.Queen{}} <> List.set(&2, C.Cell, t, j, C.Vacant{})), Move.absurd_bool(bad))
    case C.Man{_, C.Pawn{}} <> _: Empty.absurd(B.Bare(List.set(&2, C.Cell, board, i, C.Vacant{})), pieces)
    case C.Man{_, C.Rook{}} <> _: Empty.absurd(B.Bare(List.set(&2, C.Cell, board, i, C.Vacant{})), pieces)
    case C.Man{_, C.Knight{}} <> _: Empty.absurd(B.Bare(List.set(&2, C.Cell, board, i, C.Vacant{})), pieces)
    case C.Man{_, C.Bishop{}} <> _: Empty.absurd(B.Bare(List.set(&2, C.Cell, board, i, C.Vacant{})), pieces)

def capture_replace(+board: C.Board, +b: Nat, +w: Bool, bare: B.Bare(List.set(&2, C.Cell, board, b, C.Vacant{}))) ->
    B.Bare(List.set(&2, C.Cell, board, b, C.Man{w, C.King{}})):
  match board b:
    case Nil{} _: Unit{}
    case c <> t 0n:
      (_, rest) = bare
      (Unit{}, rest)
    case c <> +t 1n++j:
      (head, rest) = bare
      (head, capture_replace(t, j, w, rest))

def capture_board(+board: C.Board, +a: Nat, +b: Nat, +w: Bool, bare: B.Bare(List.set(&2, C.Cell, board, b, C.Vacant{}))) ->
    B.Bare(List.set(&2, C.Cell, List.set(&2, C.Cell, board, a, C.Vacant{}), b, C.Man{w, C.King{}})):
  match board a b:
    case Nil{} _ _: Unit{}
    case c <> t 0n 0n:
      (_, rest) = bare
      (Unit{}, rest)
    case c <> +t 1n++i 0n:
      (_, rest) = bare
      (Unit{}, B.write(t, i, C.Vacant{}, rest, Unit{}))
    case c <> +t 0n 1n++j:
      (_, rest) = bare
      (Unit{}, capture_replace(t, j, w, rest))
    case c <> +t 1n++i 1n++j:
      (head, rest) = bare
      (head, capture_board(t, i, j, w, rest))

def present(+board: C.Board, +owner: Bool, pieces: OneQueen(board, owner)) -> {has_queen(board) == True{} : Bool}:
  match board:
    case Nil{}: Empty.absurd({False{} == True{} : Bool}, pieces)
    case C.Vacant{} <> +t: present(t, owner, pieces)
    case C.Man{_, C.King{}} <> +t: present(t, owner, pieces)
    case C.Man{_, C.Queen{}} <> t: {==}
    case C.Man{_, C.Pawn{}} <> t: Empty.absurd({has_queen(board) == True{} : Bool}, pieces)
    case C.Man{_, C.Rook{}} <> t: Empty.absurd({has_queen(board) == True{} : Bool}, pieces)
    case C.Man{_, C.Knight{}} <> t: Empty.absurd({has_queen(board) == True{} : Bool}, pieces)
    case C.Man{_, C.Bishop{}} <> t: Empty.absurd({has_queen(board) == True{} : Bool}, pieces)

def rook_absent(+owner: Bool, +w: Bool, +c: C.Cell, allowed: allowed(owner, c)) -> {C.owns(~C.is_rook, w, c) == False{} : Bool}:
  match c:
    case C.Vacant{}: {==}
    case C.Man{+color, C.King{}}: Move.and_false(Bool.not(Bool.xor(color, w)))
    case C.Man{+color, C.Queen{}}: Move.and_false(Bool.not(Bool.xor(color, w)))
    case C.Man{_, C.Pawn{}}: Empty.absurd({C.owns(~C.is_rook, w, c) == False{} : Bool}, allowed)
    case C.Man{_, C.Knight{}}: Empty.absurd({C.owns(~C.is_rook, w, c) == False{} : Bool}, allowed)
    case C.Man{_, C.Bishop{}}: Empty.absurd({C.owns(~C.is_rook, w, c) == False{} : Bool}, allowed)
    case C.Man{_, C.Rook{}}: Empty.absurd({C.owns(~C.is_rook, w, c) == False{} : Bool}, allowed)

def capture_bare(+board: C.Board, +w: Bool, +a: U32, +b: U32, +z: U32, +owner: Bool, pieces: OneQueen(board, owner),
                 found: {queen(C.at(board, b)) == True{} : Bool}, regular: {z == 0 : U32},
                 ordinary: {U32.is_eq(C.delta(C.file(a), C.file(b)), 2) == False{} : Bool}) ->
    B.Bare(C.after_piece(board, w, C.King{}, a, b, z)):
  %Equal.sym(U32, z, 0, regular) : B.Bare(C.after_piece(board, w, C.King{}, a, b, _))
  +after = C.put(C.put(board, a, C.Vacant{}), b, C.Man{w, C.King{}})
  %Equal.sym(Bool, U32.is_eq(C.delta(C.file(a), C.file(b)), 2), False{}, ordinary) :
    B.Bare(C.special_squares(after, w, a, b, _, False{}))
  capture_board(board, U32.to_nat(a), U32.to_nat(b), w, erase_target(board, U32.to_nat(b), owner, pieces, found))
