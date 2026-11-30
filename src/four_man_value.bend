import Base
import ../laws/laws.bend as L
import ../laws/move_rules.bend as C
import ./material_weight.bend as W
import ./pawnless_moves.bend as P
import ./move_exact.bend as E
import ./three_man_value.bend as V
import ./three_man_move.bend as Three

# A capture can buy another hundred quiet plies. Evaluate reduced material
# using its own halfmove clock, independently of the four-man horizon.
def select(small: Bool, p: C.Position, four: Unit -> L.WDL) -> L.WDL:
  match small:
    case True{}: V.value(p)
    case False{}: four(Unit{})

def play(+p: C.Position, next: Unit -> L.WDL) -> L.WDL:
  V.select(Bool.not(L.no_moves(V.moves(p))), p, next)

def fold(+f: Nat, +xs: E.Rows, +acc: L.WDL) -> L.WDL:
  match f xs:
    case _ Nil{}: acc
    case 0n +r <> +tail:
      +q = L.child(r)
      v = select(W.single(W.pieces(q)), q, u => V.terminal(q))
      fold(0n, tail, L.better(acc, L.flip(v)))
    case 1n++n +r <> +tail:
      +q = L.child(r)
      v = select(W.single(W.pieces(q)), q, u => play(q, t => fold(n, V.moves(q), L.Loss{})))
      fold(1n+n, tail, L.better(acc, L.flip(v)))

def layer(+f: Nat, +p: C.Position) -> L.WDL:
  match f:
    case 0n: select(W.single(W.pieces(p)), p, u => V.terminal(p))
    case 1n++n: select(W.single(W.pieces(p)), p, u => play(p, t => fold(n, V.moves(p), L.Loss{})))

def value(+p: C.Position) -> L.WDL:
  layer(Nat.sub(100n, C.clock(p)), p)

def small_score(+f: Nat, +p: C.Position, +yes: {W.single(W.pieces(p)) == True{} : Bool}) -> {layer(f, p) == V.value(p) : L.WDL}:
  match f:
    case 0n:
      %Equal.sym(Bool, W.single(W.pieces(p)), True{}, yes) : {select(_, p, u => V.terminal(p)) == V.value(p) : L.WDL}
      {==}
    case 1n++n:
      %Equal.sym(Bool, W.single(W.pieces(p)), True{}, yes) :
        {select(_, p, u => play(p, t => fold(n, V.moves(p), L.Loss{}))) == V.value(p) : L.WDL}
      {==}

def reduced(+f: Nat, +p: C.Position, bound: W.Le(W.pieces(p), 1n)) -> {layer(f, p) == V.value(p) : L.WDL}:
  small_score(f, p, W.small(W.pieces(p), bound))

def terminal_zero(+p: C.Position, +small: Bool, old: {V.value(p) == V.terminal(p) : L.WDL}) ->
    {select(small, p, u => V.terminal(p)) == V.terminal(p) : L.WDL}:
  match small:
    case True{}: old
    case False{}: {==}

def at_cutoff(+p: C.Position, +eq: {Nat.sub(100n, C.clock(p)) == 0n : Nat}) -> {value(p) == V.terminal(p) : L.WDL}:
  %Equal.sym(Nat, Nat.sub(100n, C.clock(p)), 0n, eq) : {layer(_, p) == V.terminal(p) : L.WDL}
  terminal_zero(p, W.single(W.pieces(p)), V.at_cutoff(p, eq))

def terminal_live(+p: C.Position, +small: Bool, +f: Nat, old: {V.value(p) == V.terminal(p) : L.WDL},
                  empty: {L.no_moves(V.moves(p)) == True{} : Bool}) ->
    {select(small, p, u => play(p, t => fold(f, V.moves(p), L.Loss{}))) == V.terminal(p) : L.WDL}:
  match small:
    case True{}: old
    case False{}:
      %Equal.sym(Bool, L.no_moves(V.moves(p)), True{}, empty) :
        {V.select(Bool.not(_), p, t => fold(f, V.moves(p), L.Loss{})) == V.terminal(p) : L.WDL}
      {==}

def ended(+f: Nat, +p: C.Position, +empty: {L.no_moves(V.moves(p)) == True{} : Bool}) -> {layer(f, p) == V.terminal(p) : L.WDL}:
  match f:
    case 0n: terminal_zero(p, W.single(W.pieces(p)), V.inactive(Nat.sub(100n, C.clock(p)), p, V.empty_live(Three.active(p), L.no_moves(V.moves(p)), empty)))
    case 1n++n: terminal_live(p, W.single(W.pieces(p)), n, V.inactive(Nat.sub(100n, C.clock(p)), p, V.empty_live(Three.active(p), L.no_moves(V.moves(p)), empty)), empty)

def at_live(+f: Nat, +p: C.Position, large: {W.single(W.pieces(p)) == False{} : Bool},
            live: {L.no_moves(V.moves(p)) == False{} : Bool}) -> {layer(1n+f, p) == fold(f, V.moves(p), L.Loss{}) : L.WDL}:
  %Equal.sym(Bool, W.single(W.pieces(p)), False{}, large) :
    {select(_, p, u => play(p, t => fold(f, V.moves(p), L.Loss{}))) == fold(f, V.moves(p), L.Loss{}) : L.WDL}
  %Equal.sym(Bool, L.no_moves(V.moves(p)), False{}, live) :
    {V.select(Bool.not(_), p, t => fold(f, V.moves(p), L.Loss{})) == fold(f, V.moves(p), L.Loss{}) : L.WDL}
  {==}

def child_value(+f: Nat, +h: Nat, +limit: Nat, +r: C.MoveResult, room: W.Le(limit, 2n), step: P.Step(h, limit, r),
                next: {Nat.sub(100n, 1n+h) == f : Nat}) -> {layer(f, L.child(r)) == value(L.child(r)) : L.WDL}:
  match r:
    case C.Played{_, +q, True{}}:
      (paid, clock) = step
      +one = W.trans(1n+W.pieces(q), limit, 2n, paid, room)
      Equal.trans(L.WDL, layer(f, q), V.value(q), value(q), reduced(f, q, one),
        Equal.sym(L.WDL, value(q), V.value(q), reduced(Nat.sub(100n, C.clock(q)), q, one)))
    case C.Played{_, +q, False{}}:
      (_, clock) = step
      budget = Equal.trans(Nat, Nat.sub(100n, C.clock(q)), Nat.sub(100n, 1n+h), f,
        Equal.cong(Nat, Nat, n => Nat.sub(100n, n), C.clock(q), 1n+h, clock), next)
      Equal.cong(Nat, L.WDL, n => layer(n, q), f, Nat.sub(100n, C.clock(q)), Equal.sym(Nat, Nat.sub(100n, C.clock(q)), f, budget))

def fold_step(+f: Nat, +r: C.MoveResult, +rest: E.Rows, +acc: L.WDL) ->
    {fold(f, r <> rest, acc) == fold(f, rest, L.better(acc, L.flip(layer(f, L.child(r))))) : L.WDL}:
  match f:
    case 0n: {==}
    case 1n+n: {==}

def fold_empty(+f: Nat, +acc: L.WDL) -> {fold(f, [], acc) == acc : L.WDL}:
  match f:
    case 0n: {==}
    case 1n+n: {==}

def best(+f: Nat, +h: Nat, +limit: Nat, +xs: E.Rows, +acc: L.WDL, +room: W.Le(limit, 2n),
         all: P.All(h, limit, xs), +next: {Nat.sub(100n, 1n+h) == f : Nat}) ->
    {fold(f, xs, acc) == List.foldl(~&2, ~C.MoveResult, ~L.WDL, ~v => m => L.better(v, L.flip(value(L.child(m)))), xs, acc) : L.WDL}:
  match xs:
    case Nil{}: fold_empty(f, acc)
    case +r <> +tail:
      (step, rest) = all
      +q = L.child(r)
      %Equal.sym(L.WDL, fold(f, r <> tail, acc), fold(f, tail, L.better(acc, L.flip(layer(f, q)))), fold_step(f, r, tail, acc)) :
        {_ == List.foldl(~&2, ~C.MoveResult, ~L.WDL, ~v => m => L.better(v, L.flip(value(L.child(m)))), tail, L.better(acc, L.flip(value(q)))) : L.WDL}
      %Equal.sym(L.WDL, layer(f, q), value(q), child_value(f, h, limit, r, room, step, next)) :
        {fold(f, tail, L.better(acc, L.flip(_))) == List.foldl(~&2, ~C.MoveResult, ~L.WDL, ~v => m => L.better(v, L.flip(value(L.child(m)))), tail, L.better(acc, L.flip(value(q)))) : L.WDL}
      best(f, h, limit, tail, L.better(acc, L.flip(value(q))), room, rest, next)

def child_small(+h: Nat, +limit: Nat, +r: C.MoveResult, room: W.Le(limit, 1n), step: P.Step(h, limit, r)) -> W.Le(W.pieces(L.child(r)), 1n):
  match r:
    case C.Played{_, +q, False{}}:
      (bound, _) = step
      W.trans(W.pieces(q), limit, 1n, bound, room)
    case C.Played{_, +q, True{}}:
      (bound, _) = step
      W.trans(W.pieces(q), 1n+W.pieces(q), 1n, W.weaken(W.pieces(q), W.pieces(q), W.refl(W.pieces(q))),
        W.trans(1n+W.pieces(q), limit, 1n, bound, room))

def reduced_best(+h: Nat, +limit: Nat, +xs: E.Rows, +acc: L.WDL, +room: W.Le(limit, 1n), all: P.All(h, limit, xs)) ->
    {List.foldl(~&2, ~C.MoveResult, ~L.WDL, ~v => m => L.better(v, L.flip(V.value(L.child(m)))), xs, acc) ==
     List.foldl(~&2, ~C.MoveResult, ~L.WDL, ~v => m => L.better(v, L.flip(value(L.child(m)))), xs, acc) : L.WDL}:
  match xs:
    case Nil{}: {==}
    case +r <> +tail:
      (step, rest) = all
      +q = L.child(r)
      %reduced(Nat.sub(100n, C.clock(q)), q, child_small(h, limit, r, room, step)) :
        {List.foldl(~&2, ~C.MoveResult, ~L.WDL, ~v => m => L.better(v, L.flip(V.value(L.child(m)))), tail, L.better(acc, L.flip(_))) ==
         List.foldl(~&2, ~C.MoveResult, ~L.WDL, ~v => m => L.better(v, L.flip(value(L.child(m)))), tail, L.better(acc, L.flip(value(q)))) : L.WDL}
      reduced_best(h, limit, tail, L.better(acc, L.flip(value(q))), room, rest)
