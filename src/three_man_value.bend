import Base
import ../laws/move_rules.bend as C
import ../laws/laws.bend as L
import ./move_exact.bend as E
import ./three_man_moves_fast.bend as Fast
import ./three_man_move.bend as M
import ./kvk_move.bend as Move
import ./three_man_material.bend as Q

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

def child_value(+h: Nat, +f: Nat, +r: C.MoveResult, step: M.Step(h, r),
                next: {Nat.sub(100n, 1n+h) == f : Nat}) -> {at_depth(f, L.child(r)) == value(L.child(r)) : L.WDL}:
  match step:
    case Inr{inv}:
      +q = L.child(r)
      +done = no_extra(q, bare_inactive(q, inv))
      Equal.trans(L.WDL, at_depth(f, q), terminal(q), value(q), inactive(f, q, done),
        Equal.sym(L.WDL, value(q), terminal(q), inactive(Nat.sub(100n, C.clock(q)), q, done)))
    case Inl{clock}:
      +q = L.child(r)
      budget = Equal.trans(Nat, Nat.sub(100n, C.clock(q)), Nat.sub(100n, 1n+h), f,
        Equal.cong(Nat, Nat, x => Nat.sub(100n, x), C.clock(q), 1n+h, clock), next)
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

def best(+f: Nat, +h: Nat, +xs: E.Rows, +acc: L.WDL, all: M.All(h, xs), +next: {Nat.sub(100n, 1n+h) == f : Nat}) ->
    {fold(f, xs, acc) == List.foldl(~&2, ~C.MoveResult, ~L.WDL, ~v => r => L.better(v, L.flip(value(L.child(r)))), xs, acc) : L.WDL}:
  match xs:
    case Nil{}: fold_empty(f, acc)
    case +r <> +rest:
      (step, tail) = all
      +q = L.child(r)
      %Equal.sym(L.WDL, fold(f, r <> rest, acc), fold(f, rest, L.better(acc, L.flip(at_depth(f, q)))), fold_step(f, r, rest, acc)) :
        {_ == List.foldl(~&2, ~C.MoveResult, ~L.WDL, ~v => m => L.better(v, L.flip(value(L.child(m)))), rest, L.better(acc, L.flip(value(q)))) : L.WDL}
      %Equal.sym(L.WDL, at_depth(f, q), value(q), child_value(h, f, r, step, next)) :
        {fold(f, rest, L.better(acc, L.flip(_))) == List.foldl(~&2, ~C.MoveResult, ~L.WDL, ~v => m => L.better(v, L.flip(value(L.child(m)))), rest, L.better(acc, L.flip(value(q)))) : L.WDL}
      best(f, h, rest, L.better(acc, L.flip(value(q))), tail, next)

def at_live(+p: C.Position, +f: Nat, on: {live(p) == True{} : Bool}) ->
    {at_depth(1n+f, p) == fold(f, moves(p), L.Loss{}) : L.WDL}:
  %Equal.sym(Bool, live(p), True{}, on) : {select(_, p, u => fold(f, moves(p), L.Loss{})) == fold(f, moves(p), L.Loss{}) : L.WDL}
  {==}

def has_moves(+a: Bool, +e: Bool, present: {a == True{} : Bool}, live: {e == False{} : Bool}) -> {a && Bool.not(e) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, present) : {_ && Bool.not(e) == True{} : Bool}
  %Equal.sym(Bool, e, False{}, live) : {Bool.not(_) == True{} : Bool}
  {==}
