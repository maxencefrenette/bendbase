import Base
import ../laws/material.bend as M
import ../laws/move_rules.bend as C
import ../laws/laws.bend as L
import ./three_man_value.bend as V
import ./three_man_layers.bend as T
import ./three_man_material.bend as X
import ./three_man_index.bend as I

def covers(piece: X.Extra, c: M.Class) -> Bool:
  match piece c:
    case X.Queen{} M.Versus{M.Army{1n, 0n, 0n, 0n, 0n}, M.Army{0n, 0n, 0n, 0n, 0n}}: True{}
    case X.Bishop{} M.Versus{M.Army{0n, 0n, 1n, 0n, 0n}, M.Army{0n, 0n, 0n, 0n, 0n}}: True{}
    case X.Knight{} M.Versus{M.Army{0n, 0n, 0n, 1n, 0n}, M.Army{0n, 0n, 0n, 0n, 0n}}: True{}
    case _ _: False{}

def belongs(+piece: X.Extra, valid: @+board:C.Board -> Bool -> Bool, p: C.Position) -> Bool:
  match p:
    case C.Pos{+board, white, _, _, _}: covers(piece, M.class_of(board)) && valid(board, white)

def covers_own(piece: X.Extra) -> {covers(piece, X.material(piece)) == True{} : Bool}:
  match piece:
    case X.Queen{}: {==}
    case X.Bishop{}: {==}
    case X.Knight{}: {==}

def covered(+piece: X.Extra, +c: M.Class, e: {c == X.material(piece) : M.Class}) -> {covers(piece, c) == True{} : Bool}:
  %Equal.sym(M.Class, c, X.material(piece), e) : {covers(piece, _) == True{} : Bool}
  covers_own(piece)

def member_on(+piece: X.Extra, valid: @+board:C.Board -> Bool -> Bool, +board: C.Board, +w: Bool, +rights: U32, +ep: U32, +h: Nat,
              material: {M.class_of(board) == X.material(piece) : M.Class}, admitted: {valid(board, w) == True{} : Bool}) ->
    {belongs(piece, valid, C.Pos{board, w, rights, ep, h}) == True{} : Bool}:
  %Equal.sym(Bool, covers(piece, M.class_of(board)), True{}, covered(piece, M.class_of(board), material)) : {_ && valid(board, w) == True{} : Bool}
  admitted

def member(+piece: X.Extra, +p: C.Position, root: L.Root(X.material(piece), p)) -> {belongs(piece, M.admissible, p) == True{} : Bool}:
  match p:
    case C.Pos{+board, +w, +rights, +ep, +h}:
      (playable, _) = root
      (material, admitted) = playable
      member_on(piece, M.admissible, board, w, rights, ep, h, material, admitted)

def score(table: T.Table, h: Nat, +p: C.Position) -> L.WDL:
  match h:
    case 0n: T.cached(100n, 0n, table, p)
    case 1n+_: V.value(p)

def answer(inside: Bool, table: T.Table, +p: C.Position) -> Maybe<L.WDL>:
  match inside:
    case False{}: None{}
    case True{}: Some{score(table, C.clock(p), p)}

def probe(+piece: X.Extra, table: T.Table, +p: C.Position) -> Maybe<L.WDL>:
  answer(belongs(piece, M.admissible, p), table, p)

def score_correct(+h: Nat, +table: T.Table, +p: C.Position, clock: {C.clock(p) == h : Nat}, valid: T.Valid(100n, 0n, table)) ->
    {score(table, h, p) == V.value(p) : L.WDL}:
  match h:
    case 0n:
      budget = Equal.cong(Nat, Nat, n => Nat.sub(100n, n), C.clock(p), 0n, clock)
      %Equal.sym(Nat, Nat.sub(100n, C.clock(p)), 100n, budget) : {T.cached(100n, 0n, table, p) == V.at_depth(_, p) : L.WDL}
      T.correct(100n, 0n, table, p, valid)
    case 1n+n: {==}

def valid_probe(+piece: X.Extra, +table: T.Table, +p: C.Position, valid: T.Valid(100n, 0n, table), root: L.Root(X.material(piece), p)) ->
    {probe(piece, table, p) == Some{V.value(p)} : Maybe<L.WDL>}:
  %Equal.sym(Bool, belongs(piece, M.admissible, p), True{}, member(piece, p, root)) : {answer(_, table, p) == Some{V.value(p)} : Maybe<L.WDL>}
  Equal.cong(L.WDL, Maybe<L.WDL>, v => Some{v}, score(table, C.clock(p), p), V.value(p),
    score_correct(C.clock(p), table, p, {==}, valid))

def correct(+piece: X.Extra, +p: C.Position, root: L.Root(X.material(piece), p)) -> {probe(piece, T.generate(20n, 100n, 0n, I.prefix(piece)), p) == Some{V.value(p)} : Maybe<L.WDL>}:
  valid_probe(piece, T.generate(20n, 100n, 0n, I.prefix(piece)), p, T.generated(20n, 100n, 0n, I.prefix(piece)), root)
