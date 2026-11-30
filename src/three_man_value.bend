import Base
import ../laws/move_rules.bend as C
import ../laws/laws.bend as L
import ./move_exact.bend as E
import ./three_man_moves_fast.bend as Fast
import ./three_man_move.bend as M
import ./kvk_move.bend as Move
import ./three_man_material.bend as Q
import ./material_weight.bend as W
import ./pawnless_moves.bend as P

def moves(p: C.Position) -> E.Rows:
  Fast.moves(p, 64n)

def terminal_value(below: Bool, mate: Bool) -> L.WDL:
  match below mate:
    case True{} True{}: L.Loss{}
    case _ _: L.Draw{}

def terminal(+p: C.Position) -> L.WDL:
  terminal_value(Nat.is_lt(C.clock(p), 100n), L.in_check(p) && L.no_moves(moves(p)))

def select(live: Bool, p: C.Position, continuation: Unit -> L.WDL) -> L.WDL:
  match live:
    case False{}: terminal(p)
    case True{}: continuation(Unit{})

def live(+p: C.Position) -> Bool:
  M.active(p) && Bool.not(L.no_moves(moves(p)))

# Each recursive call either descends one quiet ply or advances to the
# next sibling. Captures of the extra man leave the terminal KvK valuation.
def fold(+f: Nat, +xs: E.Rows, +acc: L.WDL) -> L.WDL:
  match f xs:
    case _ Nil{}: acc
    case 0n +r <> +rest:
      fold(0n, rest, L.better(acc, L.flip(terminal(L.child(r)))))
    case 1n++n +r <> +rest:
      +p = L.child(r)
      value = select(live(p), p, _ => fold(n, moves(p), L.Loss{}))
      fold(1n+n, rest, L.better(acc, L.flip(value)))

def at_depth(+f: Nat, +p: C.Position) -> L.WDL:
  match f:
    case 0n: terminal(p)
    case 1n++n: select(live(p), p, _ => fold(n, moves(p), L.Loss{}))

def value(+p: C.Position) -> L.WDL:
  at_depth(Nat.sub(100n, C.clock(p)), p)

def inactive(+f: Nat, +p: C.Position, stopped: {live(p) == False{} : Bool}) ->
    {at_depth(f, p) == terminal(p) : L.WDL}:
  match f:
    case 0n: {==}
    case 1n++n:
      %Equal.sym(Bool, live(p), False{}, stopped) :
        {select(_, p, u => fold(n, moves(p), L.Loss{})) == terminal(p) : L.WDL}
      {==}

def no_extra(+p: C.Position, e: {M.active(p) == False{} : Bool}) -> {live(p) == False{} : Bool}:
  %Equal.sym(Bool, M.active(p), False{}, e) : {_ && Bool.not(L.no_moves(moves(p))) == False{} : Bool}
  {==}

def empty_live(+active: Bool, +empty: Bool, e: {empty == True{} : Bool}) -> {active && Bool.not(empty) == False{} : Bool}:
  match active:
    case False{}: {==}
    case True{}:
      %Equal.sym(Bool, empty, True{}, e) : {Bool.not(_) == False{} : Bool}
      {==}

def at_cutoff(+p: C.Position, eq: {Nat.sub(100n, C.clock(p)) == 0n : Nat}) -> {value(p) == terminal(p) : L.WDL}:
  %Equal.sym(Nat, Nat.sub(100n, C.clock(p)), 0n, eq) : {at_depth(_, p) == terminal(p) : L.WDL}
  {==}

def bare_inactive(+p: C.Position, inv: Move.Invariant(p)) -> {M.active(p) == False{} : Bool}:
  match p:
    case C.Pos{+board, _, _, _, _}:
      (bare, _) = inv
      Q.bare_free(board, bare)

# When at most one non-king remains, captures can only reach bare kings.
# This also covers the private KRvK tables used by four-man captures.
def last(+n: Nat, none: W.Le(n, 0n)) -> {True{} == Nat.is_eq(1n+n, 1n) : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: Empty.absurd({True{} == False{} : Bool}, none)

def present(+b: C.Board, room: W.Le(W.board(b), 1n)) -> {Q.has_extra(b) == Nat.is_eq(W.board(b), 1n) : Bool}:
  match b:
    case Nil{}: {==}
    case C.Vacant{} <> +tail: present(tail, room)
    case C.Man{_, C.King{}} <> +tail: present(tail, room)
    case C.Man{_, C.Pawn{}} <> +tail: Empty.absurd({Q.has_extra(tail) == False{} : Bool}, room)
    case C.Man{_, C.Queen{}} <> +tail: last(W.board(tail), room)
    case C.Man{_, C.Rook{}} <> +tail: last(W.board(tail), room)
    case C.Man{_, C.Bishop{}} <> +tail: last(W.board(tail), room)
    case C.Man{_, C.Knight{}} <> +tail: last(W.board(tail), room)

def activity(+p: C.Position, room: W.Le(W.pieces(p), 1n)) -> {M.active(p) == Nat.is_eq(W.pieces(p), 1n) : Bool}:
  match p:
    case C.Pos{+b, _, _, _, _}: present(b, room)

def empty_count(+n: Nat, bound: W.Le(n, 0n)) -> {Nat.is_eq(n, 1n) == False{} : Bool}:
  match n:
    case 0n: {==}
    case 1n++k: Empty.absurd({Nat.is_eq(1n+k, 1n) == False{} : Bool}, bound)

def child_value(+h: Nat, +f: Nat, +limit: Nat, +r: C.MoveResult, room: W.Le(limit, 1n), step: P.Step(h, limit, r),
                next: {Nat.sub(100n, 1n+h) == f : Nat}) -> {at_depth(f, L.child(r)) == value(L.child(r)) : L.WDL}:
  match r:
    case C.Played{_, +q, True{}}:
      (paid, _) = step
      +n = W.pieces(q)
      +none = {W.trans(1n+n, limit, 1n, paid, room) : W.Le(n, 0n)}
      +done = no_extra(q, Equal.trans(Bool, M.active(q), Nat.is_eq(n, 1n), False{}, activity(q, W.weaken(n, 0n, none)), empty_count(n, none)))
      Equal.trans(L.WDL, at_depth(f, q), terminal(q), value(q), inactive(f, q, done),
        Equal.sym(L.WDL, value(q), terminal(q), inactive(Nat.sub(100n, C.clock(q)), q, done)))
    case C.Played{_, +q, False{}}:
      (_, clock) = step
      budget = Equal.trans(Nat, Nat.sub(100n, C.clock(q)), Nat.sub(100n, 1n+h), f,
        Equal.cong(Nat, Nat, n => Nat.sub(100n, n), C.clock(q), 1n+h, clock), next)
      Equal.cong(Nat, L.WDL, n => at_depth(n, q), f, Nat.sub(100n, C.clock(q)), Equal.sym(Nat, Nat.sub(100n, C.clock(q)), f, budget))

def fold_step(+f: Nat, +r: C.MoveResult, +rest: E.Rows, +acc: L.WDL) ->
    {fold(f, r <> rest, acc) == fold(f, rest, L.better(acc, L.flip(at_depth(f, L.child(r))))) : L.WDL}:
  match f:
    case 0n: {==}
    case 1n+n: {==}

def fold_empty(+f: Nat, +acc: L.WDL) -> {fold(f, [], acc) == acc : L.WDL}:
  match f:
    case 0n: {==}
    case 1n+n: {==}

def best(+f: Nat, +h: Nat, +limit: Nat, +xs: E.Rows, +acc: L.WDL, +room: W.Le(limit, 1n), all: P.All(h, limit, xs), +next: {Nat.sub(100n, 1n+h) == f : Nat}) ->
    {fold(f, xs, acc) == List.foldl(~&2, ~C.MoveResult, ~L.WDL, ~v => m => L.better(v, L.flip(value(L.child(m)))), xs, acc) : L.WDL}:
  match xs:
    case Nil{}: fold_empty(f, acc)
    case +r <> +rest:
      (step, tail) = all
      +q = L.child(r)
      %Equal.sym(L.WDL, fold(f, r <> rest, acc), fold(f, rest, L.better(acc, L.flip(at_depth(f, q)))), fold_step(f, r, rest, acc)) :
        {_ == List.foldl(~&2, ~C.MoveResult, ~L.WDL, ~v => m => L.better(v, L.flip(value(L.child(m)))), rest, L.better(acc, L.flip(value(q)))) : L.WDL}
      %Equal.sym(L.WDL, at_depth(f, q), value(q), child_value(h, f, limit, r, room, step, next)) :
        {fold(f, rest, L.better(acc, L.flip(_))) == List.foldl(~&2, ~C.MoveResult, ~L.WDL, ~v => m => L.better(v, L.flip(value(L.child(m)))), rest, L.better(acc, L.flip(value(q)))) : L.WDL}
      best(f, h, limit, rest, L.better(acc, L.flip(value(q))), room, tail, next)

def at_live(+p: C.Position, +f: Nat, on: {live(p) == True{} : Bool}) ->
    {at_depth(1n+f, p) == fold(f, moves(p), L.Loss{}) : L.WDL}:
  %Equal.sym(Bool, live(p), True{}, on) : {select(_, p, u => fold(f, moves(p), L.Loss{})) == fold(f, moves(p), L.Loss{}) : L.WDL}
  {==}

def has_moves(+a: Bool, +e: Bool, present: {a == True{} : Bool}, live: {e == False{} : Bool}) -> {a && Bool.not(e) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, present) : {_ && Bool.not(e) == True{} : Bool}
  %Equal.sym(Bool, e, False{}, live) : {Bool.not(_) == True{} : Bool}
  {==}
