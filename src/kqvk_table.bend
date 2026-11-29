import Base
import ../laws/material.bend as M
import ../laws/move_rules.bend as C
import ../laws/laws.bend as L
import ./kqvk_value.bend as V
import ./kqvk_layers.bend as T

def covers(c: M.Class) -> Bool:
  match c:
    case M.Versus{M.Army{1n, 0n, 0n, 0n, 0n}, M.Army{0n, 0n, 0n, 0n, 0n}}: True{}
    case _: False{}

def belongs(valid: @+board:C.Board -> Bool -> Bool, p: C.Position) -> Bool:
  match p:
    case C.Pos{+board, white, _, _, _}: covers(M.class_of(board)) && valid(board, white)

def covered(+c: M.Class, e: {c == M.class_for(M.KQvK{}) : M.Class}) -> {covers(c) == True{} : Bool}:
  %Equal.sym(M.Class, c, M.class_for(M.KQvK{}), e) : {covers(_) == True{} : Bool}
  {==}

def member_on(valid: @+board:C.Board -> Bool -> Bool, +board: C.Board, +w: Bool, +rights: U32, +ep: U32, +h: Nat,
              material: {M.class_of(board) == M.class_for(M.KQvK{}) : M.Class}, admitted: {valid(board, w) == True{} : Bool}) ->
    {belongs(valid, C.Pos{board, w, rights, ep, h}) == True{} : Bool}:
  %Equal.sym(Bool, covers(M.class_of(board)), True{}, covered(M.class_of(board), material)) : {_ && valid(board, w) == True{} : Bool}
  admitted

def member(+p: C.Position, root: L.Root(M.class_for(M.KQvK{}), p)) -> {belongs(M.admissible, p) == True{} : Bool}:
  match p:
    case C.Pos{+board, +w, +rights, +ep, +h}:
      (playable, _) = root
      (material, admitted) = playable
      member_on(M.admissible, board, w, rights, ep, h, material, admitted)

def score(table: T.Table, h: Nat, +p: C.Position) -> L.WDL:
  match h:
    case 0n: T.cached(100n, 0n, table, p)
    case 1n+_: V.value(p)

def answer(inside: Bool, table: T.Table, +p: C.Position) -> Maybe<L.WDL>:
  match inside:
    case False{}: None{}
    case True{}: Some{score(table, C.clock(p), p)}

def probe(table: T.Table, +p: C.Position) -> Maybe<L.WDL>:
  answer(belongs(M.admissible, p), table, p)

def score_correct(+h: Nat, +table: T.Table, +p: C.Position, clock: {C.clock(p) == h : Nat}, valid: T.Valid(100n, 0n, table)) ->
    {score(table, h, p) == V.value(p) : L.WDL}:
  match h:
    case 0n:
      budget = Equal.cong(Nat, Nat, n => Nat.sub(100n, n), C.clock(p), 0n, clock)
      %Equal.sym(Nat, Nat.sub(100n, C.clock(p)), 100n, budget) : {T.cached(100n, 0n, table, p) == V.at_depth(_, p) : L.WDL}
      T.correct(100n, 0n, table, p, valid)
    case 1n+n: {==}

def valid_probe(+table: T.Table, +p: C.Position, valid: T.Valid(100n, 0n, table), root: L.Root(M.class_for(M.KQvK{}), p)) ->
    {probe(table, p) == Some{V.value(p)} : Maybe<L.WDL>}:
  %Equal.sym(Bool, belongs(M.admissible, p), True{}, member(p, root)) : {answer(_, table, p) == Some{V.value(p)} : Maybe<L.WDL>}
  Equal.cong(L.WDL, Maybe<L.WDL>, v => Some{v}, score(table, C.clock(p), p), V.value(p),
    score_correct(C.clock(p), table, p, {==}, valid))

def correct(+p: C.Position, root: L.Root(M.class_for(M.KQvK{}), p)) -> {probe(T.generate(20n, 100n, 0n), p) == Some{V.value(p)} : Maybe<L.WDL>}:
  valid_probe(T.generate(20n, 100n, 0n), p, T.generated(20n, 100n, 0n), root)
