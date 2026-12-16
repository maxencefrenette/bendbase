import Base
import ./wave_single.bend as One
import ../laws/material.bend as Material
import ./material_class.bend as M
import ../laws/move_rules.bend as C
import ../laws/laws.bend as L
import ./three_man_value.bend as V
import ./three_man_layers.bend as T
import ./four_man_material.bend as A
import ./three_man_index.bend as I

def belongs(+piece: A.Piece, valid: @+board:C.Board -> Bool -> Bool, p: C.Position) -> Bool:
  match p:
    case C.Pos{+board, white, _, _, _}: A.same(M.class_of(board), A.single_material(piece)) && valid(board, white)

def member_on(+piece: A.Piece, valid: @+board:C.Board -> Bool -> Bool, +board: C.Board, +w: Bool, +rights: U32, +ep: U32, +h: Nat,
              material: {M.class_of(board) == A.single_material(piece) : M.Class}, admitted: {valid(board, w) == True{} : Bool}) ->
    {belongs(piece, valid, C.Pos{board, w, rights, ep, h}) == True{} : Bool}:
  %Equal.sym(M.Class, M.class_of(board), A.single_material(piece), material) : {A.same(_, A.single_material(piece)) && valid(board, w) == True{} : Bool}
  %Equal.sym(Bool, A.same(A.single_material(piece), A.single_material(piece)), True{}, A.reflexive(A.single_material(piece))) : {_ && valid(board, w) == True{} : Bool}
  admitted

def member(+piece: A.Piece, +p: C.Position, root: A.Playable(A.single_material(piece), p)) -> {belongs(piece, Material.admissible, p) == True{} : Bool}:
  match p:
    case C.Pos{+board, +w, +rights, +ep, +h}:
      (material, admitted) = root
      member_on(piece, Material.admissible, board, w, rights, ep, h, material, admitted)

def score(table: T.Table, h: Nat, +p: C.Position) -> L.WDL:
  match h:
    case 0n: T.cached(100n, 0n, table, p)
    case 1n+_: V.value(p)

def answer(inside: Bool, table: T.Table, +p: C.Position) -> Maybe<L.WDL>:
  match inside:
    case False{}: None{}
    case True{}: Some{score(table, C.clock(p), p)}

def probe(+piece: A.Piece, table: T.Table, +p: C.Position) -> Maybe<L.WDL>:
  answer(belongs(piece, Material.admissible, p), table, p)

def score_correct(+h: Nat, +table: T.Table, +p: C.Position, clock: {C.clock(p) == h : Nat}, valid: T.Valid(100n, 0n, table)) ->
    {score(table, h, p) == V.value(p) : L.WDL}:
  match h:
    case 0n:
      budget = Equal.cong(Nat, Nat, n => Nat.sub(100n, n), C.clock(p), 0n, clock)
      %Equal.sym(Nat, Nat.sub(100n, C.clock(p)), 100n, budget) : {T.cached(100n, 0n, table, p) == V.at_depth(_, p) : L.WDL}
      T.correct(100n, 0n, table, p, valid)
    case 1n+n: {==}

def valid_probe(+piece: A.Piece, +table: T.Table, +p: C.Position, valid: T.Valid(100n, 0n, table), root: A.Playable(A.single_material(piece), p)) ->
    {probe(piece, table, p) == Some{V.value(p)} : Maybe<L.WDL>}:
  %Equal.sym(Bool, belongs(piece, Material.admissible, p), True{}, member(piece, p, root)) : {answer(_, table, p) == Some{V.value(p)} : Maybe<L.WDL>}
  Equal.cong(L.WDL, Maybe<L.WDL>, v => Some{v}, score(table, C.clock(p), p), V.value(p),
    score_correct(C.clock(p), table, p, {==}, valid))

def correct(+width: Nat, +piece: A.Piece, +p: C.Position, root: A.Playable(A.single_material(piece), p)) -> {probe(piece, One.generate(width, I.prefix(piece)), p) == Some{V.value(p)} : Maybe<L.WDL>}:
  valid_probe(piece, One.generate(width, I.prefix(piece)), p, One.generated(width, I.prefix(piece)), root)
