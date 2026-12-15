import Base
import ../laws/move_rules.bend as C
import ../laws/laws.bend as L
import ./move_exact.bend as E
import ./material_weight.bend as W
import ./pawn_progress.bend as R
import ./pawn_moves.bend as P
import ./pawnless_moves.bend as Bare
import ./four_man_value.bend as F
import ./three_man_value.bend as V
import ./kvk_move.bend as Move

# A reset pays one block of 100 plies. Between resets the clock pays one
# ply at a time. Each ply has a visit and a fold over that visit's children.
def blocks(rank: Nat) -> Nat:
  match rank:
    case 0n: 0n
    case 1n+r: 100n+blocks(r)

def twice(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+j: 2n+twice(j)

def plies(rank: Nat, h: Nat) -> Nat:
  Nat.add(Nat.sub(100n, h), blocks(rank))

def budget(+p: C.Position) -> Nat:
  2n+twice(plies(R.rank(p), C.clock(p)))

def legacy(n: Nat) -> Bool:
  match n:
    case 0n: True{}
    case 1n+0n: True{}
    case 2n+0n: True{}
    case _: False{}

def old(+n: Nat, room: W.Le(n, 2n)) -> {legacy(n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+0n: {==}
    case 2n+0n: {==}
    case 3n+j: Empty.absurd({False{} == True{} : Bool}, room)

def decide(smaller: Bool, below: Bool, +p: C.Position, children: Unit -> L.WDL) -> L.WDL:
  match smaller below:
    case True{} _: F.value(p)
    case False{} False{}: L.Draw{}
    case False{} True{}: V.select(Bool.not(L.no_moves(V.moves(p))), p, children)

type Work is Data:
  Visit{p: C.Position}
  Fold{}

def run(+f: Nat, +xs: E.Rows, +acc: L.WDL, job: Work) -> L.WDL:
  match f xs job:
    case 0n _ Visit{+p}: V.terminal(p)
    case 0n _ Fold{}: acc
    case 1n++n _ Visit{+p}:
      decide(legacy(W.pieces(p)), Nat.is_lt(C.clock(p), 100n), p, u => run(n, V.moves(p), L.Loss{}, Fold{}))
    case 1n+n Nil{} Fold{}: acc
    case 1n++n +r <> +rest Fold{}:
      +q = L.child(r)
      score = run(n, [], L.Loss{}, Visit{q})
      run(1n+n, rest, L.better(acc, L.flip(score)), Fold{})

def value(+p: C.Position) -> L.WDL:
  decide(legacy(W.pieces(p)), Nat.is_lt(C.clock(p), 100n), p,
    u => run(1n+twice(plies(R.rank(p), C.clock(p))), V.moves(p), L.Loss{}, Fold{}))

def old_score(+p: C.Position, yes: {legacy(W.pieces(p)) == True{} : Bool}) -> {value(p) == F.value(p) : L.WDL}:
  +n = twice(plies(R.rank(p), C.clock(p)))
  %Equal.sym(Bool, legacy(W.pieces(p)), True{}, yes) :
    {decide(_, Nat.is_lt(C.clock(p), 100n), p, u => run(1n+n, V.moves(p), L.Loss{}, Fold{})) == F.value(p) : L.WDL}
  {==}

def blocks_le(+a: Nat, +b: Nat, le: W.Le(a, b)) -> W.Le(blocks(a), blocks(b)):
  match a b:
    case 0n _: Unit{}
    case 1n+j 0n: Empty.absurd(W.Le(100n+blocks(j), 0n), le)
    case 1n++j 1n++k: W.plus_le(100n, blocks(j), blocks(k), blocks_le(j, k, le))

def twice_le(+a: Nat, +b: Nat, le: W.Le(a, b)) -> W.Le(twice(a), twice(b)):
  match a b:
    case 0n _: Unit{}
    case 1n+j 0n: Empty.absurd(W.Le(2n+twice(j), 0n), le)
    case 1n++j 1n++k: twice_le(j, k, le)

def quiet_step(+limit: Nat, +h: Nat, under: {Nat.is_lt(h, limit) == True{} : Bool}) ->
    {Nat.sub(limit, h) == 1n+Nat.sub(limit, 1n+h) : Nat}:
  match limit h:
    case 0n 0n: Empty.absurd({0n == 1n : Nat}, Move.absurd_bool(under))
    case 0n 1n+j: Empty.absurd({0n == 1n : Nat}, Move.absurd_bool(under))
    case 1n+0n 0n: {==}
    case 2n+j 0n: {==}
    case 1n++l 1n++j: quiet_step(l, j, under)

def child_clock(+zero: Bool, +h: Nat, +r: Nat, +q: Nat, paid: W.Le(Bare.charge(zero, q), r)) ->
    W.Le(plies(q, C.next_clock(h, zero)), Nat.add(Nat.sub(100n, 1n+h), blocks(r))):
  match zero:
    case False{}: W.plus_le(Nat.sub(100n, 1n+h), blocks(q), blocks(r), blocks_le(q, r, paid))
    case True{}:
      +extra = Nat.sub(100n, 1n+h)
      W.trans(blocks(1n+q), blocks(r), Nat.add(extra, blocks(r)), blocks_le(1n+q, r, paid), W.allowance(extra, blocks(r)))

def child_plies(+h: Nat, +r: Nat, +q: C.Position, +zero: Bool, +under: {Nat.is_lt(h, 100n) == True{} : Bool},
                paid: W.Le(Bare.charge(zero, R.rank(q)), r), clock: {C.clock(q) == C.next_clock(h, zero) : Nat}) ->
    W.Le(1n+plies(R.rank(q), C.clock(q)), plies(r, h)):
  %Equal.sym(Nat, C.clock(q), C.next_clock(h, zero), clock) : W.Le(1n+plies(R.rank(q), _), plies(r, h))
  %Equal.sym(Nat, Nat.sub(100n, h), 1n+Nat.sub(100n, 1n+h), quiet_step(100n, h, under)) :
    W.Le(1n+plies(R.rank(q), C.next_clock(h, zero)), Nat.add(_, blocks(r)))
  child_clock(zero, h, r, R.rank(q), paid)

def budget_step(+h: Nat, +r: Nat, +row: C.MoveResult, step: P.Step(h, r, row), under: {Nat.is_lt(h, 100n) == True{} : Bool}) ->
    W.Le(budget(L.child(row)), twice(plies(r, h))):
  match row:
    case C.Played{_, +q, +zero}:
      (paid, clock) = step
      twice_le(1n+plies(R.rank(q), C.clock(q)), plies(r, h), child_plies(h, r, q, zero, under, paid, clock))

# Once both depths cover the remaining moves, more fuel changes no
# result. This also lets a reflected position use a different pawn budget.
def cutoff_same(+old: Bool, +p: C.Position, +a: L.WDL, +b: L.WDL) ->
    {decide(old, False{}, p, u => a) == decide(old, False{}, p, u => b) : L.WDL}:
  match old:
    case True{}: {==}
    case False{}: {==}

def compare(+p: C.Position, +under: Bool, +a: L.WDL, +b: L.WDL,
            same: {under == True{} : Bool} -> {a == b : L.WDL}) ->
    {decide(legacy(W.pieces(p)), under, p, u => a) == decide(legacy(W.pieces(p)), under, p, u => b) : L.WDL}:
  match under:
    case True{}: Equal.cong(L.WDL, L.WDL, v => decide(legacy(W.pieces(p)), True{}, p, u => v), a, b, same({==}))
    case False{}: cutoff_same(legacy(W.pieces(p)), p, a, b)

def compare_rows(+f: Nat, +xs: E.Rows, +g: Nat, +h: Nat, +r: Nat, +acc: L.WDL, +all: P.All(h, r, xs),
                 +under: {Nat.is_lt(h, 100n) == True{} : Bool}, +left: W.Le(twice(plies(r, h)), f), +right: W.Le(twice(plies(r, h)), g)) ->
    {run(1n+f, xs, acc, Fold{}) == run(1n+g, xs, acc, Fold{}) : L.WDL}:
  match f xs g:
    case _ Nil{} _: {==}
    case 0n +row <> _ _:
      (step, _) = all
      Empty.absurd({run(1n, xs, acc, Fold{}) == run(1n+g, xs, acc, Fold{}) : L.WDL},
        W.trans(budget(L.child(row)), twice(plies(r, h)), 0n, budget_step(h, r, row, step, under), left))
    case 1n +row <> _ _:
      (step, _) = all
      Empty.absurd({run(2n, xs, acc, Fold{}) == run(1n+g, xs, acc, Fold{}) : L.WDL},
        W.trans(budget(L.child(row)), twice(plies(r, h)), 1n, budget_step(h, r, row, step, under), left))
    case 2n+_ +row <> _ 0n:
      (step, _) = all
      Empty.absurd({run(1n+f, xs, acc, Fold{}) == run(1n, xs, acc, Fold{}) : L.WDL},
        W.trans(budget(L.child(row)), twice(plies(r, h)), 0n, budget_step(h, r, row, step, under), right))
    case 2n+_ +row <> _ 1n:
      (step, _) = all
      Empty.absurd({run(1n+f, xs, acc, Fold{}) == run(2n, xs, acc, Fold{}) : L.WDL},
        W.trans(budget(L.child(row)), twice(plies(r, h)), 1n, budget_step(h, r, row, step, under), right))
    case 2n++i +row <> +rest 2n++j:
      (+step, tail) = all
      +q = L.child(row)
      +paid = budget_step(h, r, row, step, under)
      a = W.trans(budget(q), twice(plies(r, h)), f, paid, left)
      b = W.trans(budget(q), twice(plies(r, h)), g, paid, right)
      +v = run(f, [], L.Loss{}, Visit{q})
      +next = L.better(acc, L.flip(v))
      %compare(q, Nat.is_lt(C.clock(q), 100n), run(1n+i, V.moves(q), L.Loss{}, Fold{}), run(1n+j, V.moves(q), L.Loss{}, Fold{}),
        below => compare_rows(i, V.moves(q), j, C.clock(q), R.rank(q), L.Loss{}, P.legal(q), below, a, b)) :
        {run(1n+f, rest, next, Fold{}) == run(1n+g, rest, L.better(acc, L.flip(_)), Fold{}) : L.WDL}
      compare_rows(f, rest, g, h, r, next, tail, under, left, right)

def enough(+f: Nat, +p: C.Position, room: W.Le(budget(p), f)) -> {run(f, [], L.Loss{}, Visit{p}) == value(p) : L.WDL}:
  match f:
    case 0n: Empty.absurd({run(f, [], L.Loss{}, Visit{p}) == value(p) : L.WDL}, room)
    case 1n: Empty.absurd({run(f, [], L.Loss{}, Visit{p}) == value(p) : L.WDL}, room)
    case 2n++n:
      +h = C.clock(p)
      +r = R.rank(p)
      +j = twice(plies(r, h))
      compare(p, Nat.is_lt(h, 100n), run(1n+n, V.moves(p), L.Loss{}, Fold{}), run(1n+j, V.moves(p), L.Loss{}, Fold{}),
        below => compare_rows(n, V.moves(p), j, h, r, L.Loss{}, P.legal(p), below, room, W.refl(j)))

def folded(+h: Nat, +r: Nat, +xs: E.Rows, +acc: L.WDL, all: P.All(h, r, xs), +under: {Nat.is_lt(h, 100n) == True{} : Bool}) ->
    {run(1n+twice(plies(r, h)), xs, acc, Fold{}) ==
      List.foldl(~&2, ~C.MoveResult, ~L.WDL, ~v => m => L.better(v, L.flip(value(L.child(m)))), xs, acc) : L.WDL}:
  match xs:
    case Nil{}: {==}
    case +row <> +rest:
      (step, tail) = all
      +f = twice(plies(r, h))
      +q = L.child(row)
      %Equal.sym(L.WDL, run(f, [], L.Loss{}, Visit{q}), value(q), enough(f, q, budget_step(h, r, row, step, under))) :
        {run(1n+f, rest, L.better(acc, L.flip(_)), Fold{}) ==
         List.foldl(~&2, ~C.MoveResult, ~L.WDL, ~v => m => L.better(v, L.flip(value(L.child(m)))), rest, L.better(acc, L.flip(value(q)))) : L.WDL}
      folded(h, r, rest, L.better(acc, L.flip(value(q))), tail, under)

def optimal(+p: C.Position, large: {legacy(W.pieces(p)) == False{} : Bool}, +under: {Nat.is_lt(C.clock(p), 100n) == True{} : Bool},
            live: {L.no_moves(V.moves(p)) == False{} : Bool}) -> {value(p) == L.best_child(~q => L.flip(value(q)), V.moves(p)) : L.WDL}:
  +h = C.clock(p)
  +r = R.rank(p)
  +f = twice(plies(r, h))
  %Equal.sym(Bool, legacy(W.pieces(p)), False{}, large) : {decide(_, Nat.is_lt(h, 100n), p, u => run(1n+f, V.moves(p), L.Loss{}, Fold{})) == L.best_child(~q => L.flip(value(q)), V.moves(p)) : L.WDL}
  %Equal.sym(Bool, Nat.is_lt(h, 100n), True{}, under) : {decide(False{}, _, p, u => run(1n+f, V.moves(p), L.Loss{}, Fold{})) == L.best_child(~q => L.flip(value(q)), V.moves(p)) : L.WDL}
  %Equal.sym(Bool, L.no_moves(V.moves(p)), False{}, live) : {V.select(Bool.not(_), p, u => run(1n+f, V.moves(p), L.Loss{}, Fold{})) == L.best_child(~q => L.flip(value(q)), V.moves(p)) : L.WDL}
  folded(h, r, V.moves(p), L.Loss{}, P.legal(p), under)

def at_limit(+small: Bool, +p: C.Position, children: Unit -> L.WDL, old_draw: {F.value(p) == L.Draw{} : L.WDL}) ->
    {decide(small, False{}, p, children) == L.Draw{} : L.WDL}:
  match small:
    case True{}: old_draw
    case False{}: {==}

def cutoff(+p: C.Position, past: {Nat.is_lt(C.clock(p), 100n) == False{} : Bool}, old_draw: {F.value(p) == L.Draw{} : L.WDL}) ->
    {value(p) == L.Draw{} : L.WDL}:
  +f = {1n+twice(plies(R.rank(p), C.clock(p))) : Nat}
  %Equal.sym(Bool, Nat.is_lt(C.clock(p), 100n), False{}, past) :
    {decide(legacy(W.pieces(p)), _, p, u => run(f, V.moves(p), L.Loss{}, Fold{})) == L.Draw{} : L.WDL}
  at_limit(legacy(W.pieces(p)), p, u => run(f, V.moves(p), L.Loss{}, Fold{}), old_draw)

def stopped(+small: Bool, +under: Bool, +p: C.Position, children: Unit -> L.WDL,
            clock: {Nat.is_lt(C.clock(p), 100n) == under : Bool}, empty: {L.no_moves(V.moves(p)) == True{} : Bool},
            old_end: {F.value(p) == V.terminal(p) : L.WDL}) -> {decide(small, under, p, children) == V.terminal(p) : L.WDL}:
  match small under:
    case True{} _: old_end
    case False{} False{}:
      %Equal.sym(Bool, Nat.is_lt(C.clock(p), 100n), False{}, clock) : {L.Draw{} == V.terminal_value(_, L.in_check(p) && L.no_moves(V.moves(p))) : L.WDL}
      {==}
    case False{} True{}:
      %Equal.sym(Bool, L.no_moves(V.moves(p)), True{}, empty) : {V.select(Bool.not(_), p, children) == V.terminal(p) : L.WDL}
      {==}

def ended(+p: C.Position, +empty: {L.no_moves(V.moves(p)) == True{} : Bool}) -> {value(p) == V.terminal(p) : L.WDL}:
  stopped(legacy(W.pieces(p)), Nat.is_lt(C.clock(p), 100n), p,
    u => run(1n+twice(plies(R.rank(p), C.clock(p))), V.moves(p), L.Loss{}, Fold{}), {==}, empty, F.ended(Nat.sub(100n, C.clock(p)), p, empty))

def child_bound(+h: Nat, +limit: Nat, +r: C.MoveResult, room: W.Le(limit, 2n), step: Bare.Step(h, limit, r)) -> W.Le(W.pieces(L.child(r)), 2n):
  match r:
    case C.Played{_, +q, False{}}:
      (bound, _) = step
      W.trans(W.pieces(q), limit, 2n, bound, room)
    case C.Played{_, +q, True{}}:
      (bound, _) = step
      W.trans(W.pieces(q), 1n+W.pieces(q), 2n, W.weaken(W.pieces(q), W.pieces(q), W.refl(W.pieces(q))),
        W.trans(1n+W.pieces(q), limit, 2n, bound, room))

def old_best(+h: Nat, +limit: Nat, +xs: E.Rows, +acc: L.WDL, +room: W.Le(limit, 2n), all: Bare.All(h, limit, xs)) ->
    {List.foldl(~&2, ~C.MoveResult, ~L.WDL, ~v => m => L.better(v, L.flip(F.value(L.child(m)))), xs, acc) ==
     List.foldl(~&2, ~C.MoveResult, ~L.WDL, ~v => m => L.better(v, L.flip(value(L.child(m)))), xs, acc) : L.WDL}:
  match xs:
    case Nil{}: {==}
    case +r <> +tail:
      (step, rest) = all
      +q = L.child(r)
      %old_score(q, old(W.pieces(q), child_bound(h, limit, r, room, step))) :
        {List.foldl(~&2, ~C.MoveResult, ~L.WDL, ~v => m => L.better(v, L.flip(F.value(L.child(m)))), tail, L.better(acc, L.flip(_))) ==
         List.foldl(~&2, ~C.MoveResult, ~L.WDL, ~v => m => L.better(v, L.flip(value(L.child(m)))), tail, L.better(acc, L.flip(value(q)))) : L.WDL}
      old_best(h, limit, tail, L.better(acc, L.flip(value(q))), room, rest)

def old_optimal(+p: C.Position, +room: W.Le(W.pieces(p), 2n), eq: {F.value(p) == L.best_child(~q => L.flip(F.value(q)), V.moves(p)) : L.WDL}) ->
    {value(p) == L.best_child(~q => L.flip(value(q)), V.moves(p)) : L.WDL}:
  %Equal.sym(L.WDL, value(p), F.value(p), old_score(p, old(W.pieces(p), room))) : {_ == L.best_child(~q => L.flip(value(q)), V.moves(p)) : L.WDL}
  Equal.trans(L.WDL, F.value(p), L.best_child(~q => L.flip(F.value(q)), V.moves(p)), L.best_child(~q => L.flip(value(q)), V.moves(p)),
    eq, old_best(C.clock(p), W.pieces(p), V.moves(p), L.Loss{}, room, Bare.legal(p, room)))
