import Base
import ../laws/material.bend as Material
import ./material_class.bend as M
import ../laws/move_rules.bend as C
import ./bare_board.bend as B
import ./kvk_move.bend as Move
import ./king_safety.bend as K

type Extra is Data:
  Queen{}
  Bishop{}
  Knight{}

def kind(piece: Extra) -> C.KindOfMan:
  match piece:
    case Queen{}: C.Queen{}
    case Bishop{}: C.Bishop{}
    case Knight{}: C.Knight{}

def army(piece: Extra) -> Material.Army:
  Material.add(kind(piece), B.empty_army())

def material(piece: Extra) -> M.Class:
  M.Versus{army(piece), B.empty_army()}

# The owner is the color of the only extra man. Removing its square
# leaves a board containing only kings and empty squares.
def OneExtra(+board: C.Board, +owner: Bool) -> Data:
  match board:
    case Nil{}: Empty
    case C.Vacant{} <> rest: OneExtra(rest, owner)
    case C.Man{_, C.King{}} <> rest: OneExtra(rest, owner)
    case C.Man{color, C.Queen{}} <> rest:
      Sigma<&2, &2, {color == owner : Bool}, _ => B.Bare(rest)>
    case C.Man{color, C.Bishop{}} <> rest:
      Sigma<&2, &2, {color == owner : Bool}, _ => B.Bare(rest)>
    case C.Man{color, C.Knight{}} <> rest:
      Sigma<&2, &2, {color == owner : Bool}, _ => B.Bare(rest)>
    case _ <> _: Empty

def remove(k: C.KindOfMan, s: Material.Army) -> Material.Army:
  match k s:
    case C.Queen{} Material.Army{p, n, b, r, 1n+q}: Material.Army{p, n, b, r, q}
    case C.Bishop{} Material.Army{p, n, 1n+b, r, q}: Material.Army{p, n, b, r, q}
    case C.Knight{} Material.Army{p, 1n+n, b, r, q}: Material.Army{p, n, b, r, q}
    case _ other: other

def before_extra(+piece: Extra, +s: Material.Army, eq: {Material.add(kind(piece), s) == army(piece) : Material.Army}) ->
    {s == B.empty_army() : Material.Army}:
  match piece s:
    case Queen{} Material.Army{+p, +n, +b, +r, +q}:
      Equal.cong(Material.Army, Material.Army, remove(C.Queen{}), Material.add(C.Queen{}, Material.Army{p, n, b, r, q}), army(Queen{}), eq)
    case Bishop{} Material.Army{+p, +n, +b, +r, +q}:
      Equal.cong(Material.Army, Material.Army, remove(C.Bishop{}), Material.add(C.Bishop{}, Material.Army{p, n, b, r, q}), army(Bishop{}), eq)
    case Knight{} Material.Army{+p, +n, +b, +r, +q}:
      Equal.cong(Material.Army, Material.Army, remove(C.Knight{}), Material.add(C.Knight{}, Material.Army{p, n, b, r, q}), army(Knight{}), eq)

def counted(+k: C.KindOfMan, +s: Material.Army, +goal: Material.Army, eq: {s == goal : Material.Army}, has: B.Positive(B.count_kind(k, s))) ->
    B.Positive(B.count_kind(k, goal)):
  %eq : B.Positive(B.count_kind(k, _))
  has

def bare_sides(+board: C.Board, +owner: Bool, strong: {Material.army(board, owner) == B.empty_army() : Material.Army},
               weak: {Material.army(board, Bool.not(owner)) == B.empty_army() : Material.Army}) -> B.Bare(board):
  match owner:
    case True{}: B.from_counts(board, strong, weak)
    case False{}: B.from_counts(board, weak, strong)

def NonKing(k: C.KindOfMan) -> Type:
  match k:
    case C.King{}: Empty
    case _: Unit

def add_positive(+k: C.KindOfMan, +s: Material.Army, nonking: NonKing(k)) -> B.Positive(B.count_kind(k, Material.add(k, s))):
  match k s:
    case C.King{} _: nonking
    case C.Queen{} Material.Army{_, _, _, _, _}: Unit{}
    case C.Rook{} Material.Army{_, _, _, _, _}: Unit{}
    case C.Bishop{} Material.Army{_, _, _, _, _}: Unit{}
    case C.Knight{} Material.Army{_, _, _, _, _}: Unit{}
    case C.Pawn{} Material.Army{_, _, _, _, _}: Unit{}

# A positive count in a singleton army identifies the man on the square.
def identify(+piece: Extra, +k: C.KindOfMan, has: B.Positive(B.count_kind(k, army(piece)))) -> {k == kind(piece) : C.KindOfMan}:
  match piece k:
    case Queen{} C.Queen{}: {==}
    case Bishop{} C.Bishop{}: {==}
    case Knight{} C.Knight{}: {==}
    case Queen{} C.King{}: Empty.absurd({k == kind(piece) : C.KindOfMan}, has)
    case Queen{} C.Bishop{}: Empty.absurd({k == kind(piece) : C.KindOfMan}, has)
    case Queen{} C.Knight{}: Empty.absurd({k == kind(piece) : C.KindOfMan}, has)
    case Queen{} C.Rook{}: Empty.absurd({k == kind(piece) : C.KindOfMan}, has)
    case Queen{} C.Pawn{}: Empty.absurd({k == kind(piece) : C.KindOfMan}, has)
    case Bishop{} C.King{}: Empty.absurd({k == kind(piece) : C.KindOfMan}, has)
    case Bishop{} C.Queen{}: Empty.absurd({k == kind(piece) : C.KindOfMan}, has)
    case Bishop{} C.Knight{}: Empty.absurd({k == kind(piece) : C.KindOfMan}, has)
    case Bishop{} C.Rook{}: Empty.absurd({k == kind(piece) : C.KindOfMan}, has)
    case Bishop{} C.Pawn{}: Empty.absurd({k == kind(piece) : C.KindOfMan}, has)
    case Knight{} C.King{}: Empty.absurd({k == kind(piece) : C.KindOfMan}, has)
    case Knight{} C.Queen{}: Empty.absurd({k == kind(piece) : C.KindOfMan}, has)
    case Knight{} C.Bishop{}: Empty.absurd({k == kind(piece) : C.KindOfMan}, has)
    case Knight{} C.Rook{}: Empty.absurd({k == kind(piece) : C.KindOfMan}, has)
    case Knight{} C.Pawn{}: Empty.absurd({k == kind(piece) : C.KindOfMan}, has)

def place_extra(+piece: Extra, +owner: Bool, +rest: C.Board, bare: B.Bare(rest)) -> OneExtra(C.Man{owner, kind(piece)} <> rest, owner):
  match piece:
    case Queen{}: ({==}, bare)
    case Bishop{}: ({==}, bare)
    case Knight{}: ({==}, bare)

def strong_extra(+k: C.KindOfMan, +piece: Extra, +rest: C.Board, +owner: Bool, nonking: NonKing(k),
                 +strong: {Material.add(k, Material.army(rest, owner)) == army(piece) : Material.Army},
                 weak: {Material.army(rest, Bool.not(owner)) == B.empty_army() : Material.Army}) ->
    OneExtra(C.Man{owner, k} <> rest, owner):
  +s = Material.army(rest, owner)
  +same = identify(piece, k, counted(k, Material.add(k, s), army(piece), strong, add_positive(k, s, nonking)))
  counts = Equal.trans(Material.Army, Material.add(kind(piece), s), Material.add(k, s), army(piece),
             Equal.cong(C.KindOfMan, Material.Army, j => Material.add(j, s), kind(piece), k, Equal.sym(C.KindOfMan, k, kind(piece), same)), strong)
  %Equal.sym(C.KindOfMan, k, kind(piece), same) : OneExtra(C.Man{owner, _} <> rest, owner)
  place_extra(piece, owner, rest, bare_sides(rest, owner, before_extra(piece, s, counts), weak))

def strong_piece(+k: C.KindOfMan, +piece: Extra, +rest: C.Board, +owner: Bool,
                 strong: {Material.add(k, Material.army(rest, owner)) == army(piece) : Material.Army},
                 weak: {Material.army(rest, Bool.not(owner)) == B.empty_army() : Material.Army},
                 recurse: {Material.army(rest, owner) == army(piece) : Material.Army} -> OneExtra(rest, owner)) ->
    OneExtra(C.Man{owner, k} <> rest, owner):
  match k:
    case C.King{}: recurse(strong)
    case C.Queen{}: strong_extra(k, piece, rest, owner, Unit{}, strong, weak)
    case C.Bishop{}: strong_extra(k, piece, rest, owner, Unit{}, strong, weak)
    case C.Knight{}: strong_extra(k, piece, rest, owner, Unit{}, strong, weak)
    case C.Rook{}: strong_extra(k, piece, rest, owner, Unit{}, strong, weak)
    case C.Pawn{}: strong_extra(k, piece, rest, owner, Unit{}, strong, weak)

def weak_piece(+rest: C.Board, +owner: Bool, +color: Bool, +k: C.KindOfMan,
               weak: {Material.add(k, Material.army(rest, color)) == B.empty_army() : Material.Army},
               recurse: {Material.army(rest, color) == B.empty_army() : Material.Army} -> OneExtra(rest, owner)) ->
    OneExtra(C.Man{color, k} <> rest, owner):
  B.unpack(B.BareKind(k), {Material.army(rest, color) == B.empty_army() : Material.Army}, OneExtra(C.Man{color, k} <> rest, owner),
    B.undo_add(k, Material.army(rest, color), weak), king => tail =>
      %Equal.sym(C.KindOfMan, k, C.King{}, B.king_id(k, king)) : OneExtra(C.Man{color, _} <> rest, owner)
      recurse(tail))

def from_armies(+board: C.Board, +piece: Extra, +owner: Bool,
                strong: {Material.army(board, owner) == army(piece) : Material.Army},
                +weak: {Material.army(board, Bool.not(owner)) == B.empty_army() : Material.Army}) -> OneExtra(board, owner):
  match board:
    case Nil{}:
      match piece:
        case Queen{}: B.impossible_army(C.Queen{}, army(Queen{}), Equal.sym(Material.Army, B.empty_army(), army(Queen{}), strong), Unit{})
        case Bishop{}: B.impossible_army(C.Bishop{}, army(Bishop{}), Equal.sym(Material.Army, B.empty_army(), army(Bishop{}), strong), Unit{})
        case Knight{}: B.impossible_army(C.Knight{}, army(Knight{}), Equal.sym(Material.Army, B.empty_army(), army(Knight{}), strong), Unit{})
    case C.Vacant{} <> +rest: from_armies(rest, piece, owner, strong, weak)
    case C.Man{True{}, +k} <> +rest:
      match owner:
        case True{}: strong_piece(k, piece, rest, True{}, strong, weak, tail => from_armies(rest, piece, True{}, tail, weak))
        case False{}: weak_piece(rest, False{}, True{}, k, weak, tail => from_armies(rest, piece, False{}, strong, tail))
    case C.Man{False{}, +k} <> +rest:
      match owner:
        case True{}: weak_piece(rest, True{}, False{}, k, weak, tail => from_armies(rest, piece, True{}, strong, tail))
        case False{}: strong_piece(k, piece, rest, False{}, strong, weak, tail => from_armies(rest, piece, False{}, tail, weak))

def Sides(+board: C.Board) -> Data:
  Sigma<&2, &2, Bool, owner => OneExtra(board, owner)>

def Armies(+piece: Extra, c: M.Class) -> Type:
  match c:
    case M.Versus{a, b}: {a == army(piece) : Material.Army} & {b == B.empty_army() : Material.Army}

def classified(+piece: Extra, +c: M.Class, e: {material(piece) == c : M.Class}) -> Armies(piece, c):
  %e : Armies(piece, _)
  ({==}, {==})

def unorient(+piece: Extra, +board: C.Board, +swap: Bool, pair: Armies(piece, M.orient(swap, Material.army(board, True{}), Material.army(board, False{})))) -> Sides(board):
  match swap:
    case False{}:
      (q, k) = pair
      (True{}, from_armies(board, piece, True{}, q, k))
    case True{}:
      (q, k) = pair
      (False{}, from_armies(board, piece, False{}, q, k))

def from_class(+piece: Extra, +board: C.Board, e: {M.class_of(board) == material(piece) : M.Class}) -> Sides(board):
  unorient(piece, board, Cmp.is_lt(M.order(Material.army(board, True{}), Material.army(board, False{}))),
    classified(piece, M.class_of(board), Equal.sym(M.Class, M.class_of(board), material(piece), e)))

def allowed(owner: Bool, cell: C.Cell) -> Data:
  match cell:
    case C.Vacant{}: Unit
    case C.Man{_, C.King{}}: Unit
    case C.Man{color, C.Queen{}}: {color == owner : Bool}
    case C.Man{color, C.Bishop{}}: {color == owner : Bool}
    case C.Man{color, C.Knight{}}: {color == owner : Bool}
    case _: Empty

def from_bare(+owner: Bool, +c: C.Cell, bare: B.BareCell(c)) -> allowed(owner, c):
  match c:
    case C.Vacant{}: Unit{}
    case C.Man{+color, +k}:
      %Equal.sym(C.KindOfMan, k, C.King{}, B.king_id(k, bare)) : allowed(owner, C.Man{color, _})
      Unit{}

def lookup_extra(+owner: Bool, +head: C.Cell, +rest: C.Board, +i: Nat,
                 here: allowed(owner, head), bare: B.Bare(rest)) ->
    allowed(owner, C.get_cell(List.get(&2, C.Cell, head <> rest, i))):
  match i:
    case 0n: here
    case 1n++j: from_bare(owner, C.get_cell(List.get(&2, C.Cell, rest, j)), B.lookup(rest, j, bare))

def lookup(+board: C.Board, +i: Nat, +owner: Bool, pieces: OneExtra(board, owner)) ->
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
    case C.Man{+color, C.Queen{}} <> +rest:
      (here, bare) = pieces
      lookup_extra(owner, C.Man{color, C.Queen{}}, rest, i, here, bare)
    case C.Man{+color, C.Bishop{}} <> +rest:
      (here, bare) = pieces
      lookup_extra(owner, C.Man{color, C.Bishop{}}, rest, i, here, bare)
    case C.Man{+color, C.Knight{}} <> +rest:
      (here, bare) = pieces
      lookup_extra(owner, C.Man{color, C.Knight{}}, rest, i, here, bare)
    case C.Man{_, C.Pawn{}} <> _: Empty.absurd(allowed(owner, C.get_cell(List.get(&2, C.Cell, board, i))), pieces)
    case C.Man{_, C.Rook{}} <> _: Empty.absurd(allowed(owner, C.get_cell(List.get(&2, C.Cell, board, i))), pieces)

def extra(c: C.Cell) -> Bool:
  match c:
    case C.Man{_, C.Rook{}}: True{}
    case C.Man{_, C.Queen{}}: True{}
    case C.Man{_, C.Bishop{}}: True{}
    case C.Man{_, C.Knight{}}: True{}
    case _: False{}

def has_extra(board: C.Board) -> Bool:
  match board:
    case Nil{}: False{}
    case c <> t: extra(c) || has_extra(t)

def bare_cell(+c: C.Cell, b: B.BareCell(c)) -> {extra(c) == False{} : Bool}:
  match c:
    case C.Vacant{}: {==}
    case C.Man{+color, +k}:
      %Equal.sym(C.KindOfMan, k, C.King{}, B.king_id(k, b)) : {extra(C.Man{color, _}) == False{} : Bool}
      {==}

def bare_free(+board: C.Board, bare: B.Bare(board)) -> {has_extra(board) == False{} : Bool}:
  match board:
    case Nil{}: {==}
    case +c <> +t:
      (head, tail) = bare
      B.or_false(extra(c), has_extra(t), bare_cell(c, head), bare_free(t, tail))

def erase_only_extra(+head: C.Cell, +tail: C.Board, +i: Nat, +bare: B.Bare(tail),
                     found: {extra(C.get_cell(List.get(&2, C.Cell, head <> tail, i))) == True{} : Bool}) ->
    B.Bare(List.set(&2, C.Cell, head <> tail, i, C.Vacant{})):
  match i:
    case 0n: (Unit{}, bare)
    case 1n++j:
      +c = C.get_cell(List.get(&2, C.Cell, tail, j))
      bad = Equal.trans(Bool, False{}, extra(c), True{}, Equal.sym(Bool, extra(c), False{}, bare_cell(c, B.lookup(tail, j, bare))), found)
      Empty.absurd(B.Bare(head <> List.set(&2, C.Cell, tail, j, C.Vacant{})), Move.absurd_bool(bad))

# Deleting the extra man makes the remaining board bare, even if another
# square is cleared first to lift the moving king.
def erase_target(+board: C.Board, +i: Nat, +owner: Bool, pieces: OneExtra(board, owner),
                 found: {extra(C.get_cell(List.get(&2, C.Cell, board, i))) == True{} : Bool}) ->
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
      (_, bare) = pieces
      erase_only_extra(C.Man{color, C.Queen{}}, t, i, bare, found)
    case C.Man{+color, C.Bishop{}} <> +t:
      (_, bare) = pieces
      erase_only_extra(C.Man{color, C.Bishop{}}, t, i, bare, found)
    case C.Man{+color, C.Knight{}} <> +t:
      (_, bare) = pieces
      erase_only_extra(C.Man{color, C.Knight{}}, t, i, bare, found)
    case C.Man{_, C.Pawn{}} <> _: Empty.absurd(B.Bare(List.set(&2, C.Cell, board, i, C.Vacant{})), pieces)
    case C.Man{_, C.Rook{}} <> _: Empty.absurd(B.Bare(List.set(&2, C.Cell, board, i, C.Vacant{})), pieces)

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

def present(+board: C.Board, +owner: Bool, pieces: OneExtra(board, owner)) -> {has_extra(board) == True{} : Bool}:
  match board:
    case Nil{}: Empty.absurd({False{} == True{} : Bool}, pieces)
    case C.Vacant{} <> +t: present(t, owner, pieces)
    case C.Man{_, C.King{}} <> +t: present(t, owner, pieces)
    case C.Man{_, C.Queen{}} <> t: {==}
    case C.Man{_, C.Bishop{}} <> t: {==}
    case C.Man{_, C.Knight{}} <> t: {==}
    case C.Man{_, C.Pawn{}} <> t: Empty.absurd({has_extra(board) == True{} : Bool}, pieces)
    case C.Man{_, C.Rook{}} <> t: Empty.absurd({has_extra(board) == True{} : Bool}, pieces)

def rook_absent(+owner: Bool, +w: Bool, +c: C.Cell, allowed: allowed(owner, c)) -> {C.owns(~C.is_rook, w, c) == False{} : Bool}:
  match c:
    case C.Vacant{}: {==}
    case C.Man{+color, C.King{}}: Move.and_false(Bool.not(Bool.xor(color, w)))
    case C.Man{+color, C.Queen{}}: Move.and_false(Bool.not(Bool.xor(color, w)))
    case C.Man{+color, C.Bishop{}}: Move.and_false(Bool.not(Bool.xor(color, w)))
    case C.Man{+color, C.Knight{}}: Move.and_false(Bool.not(Bool.xor(color, w)))
    case C.Man{_, C.Pawn{}}: Empty.absurd({C.owns(~C.is_rook, w, c) == False{} : Bool}, allowed)
    case C.Man{_, C.Rook{}}: Empty.absurd({C.owns(~C.is_rook, w, c) == False{} : Bool}, allowed)

def capture_bare(+board: C.Board, +w: Bool, +a: U32, +b: U32, +z: U32, +owner: Bool, pieces: OneExtra(board, owner),
                 found: {extra(C.at(board, b)) == True{} : Bool}, regular: {z == 0 : U32},
                 ordinary: {U32.is_eq(C.delta(C.file(a), C.file(b)), 2) == False{} : Bool}) ->
    B.Bare(C.after_piece(board, w, C.King{}, a, b, z)):
  %Equal.sym(U32, z, 0, regular) : B.Bare(C.after_piece(board, w, C.King{}, a, b, _))
  +after = C.put(C.put(board, a, C.Vacant{}), b, C.Man{w, C.King{}})
  %Equal.sym(Bool, U32.is_eq(C.delta(C.file(a), C.file(b)), 2), False{}, ordinary) :
    B.Bare(C.special_squares(after, w, a, b, _, False{}))
  capture_board(board, U32.to_nat(a), U32.to_nat(b), w, erase_target(board, U32.to_nat(b), owner, pieces, found))
