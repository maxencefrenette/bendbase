import Base
import ./fixed_move.bend as H
import ../laws/move_rules.bend as C
import ../laws/laws.bend as L
import ./sparse_board.bend as B
import ./sparse_moves.bend as P
import ./previous_mover.bend as Prev
import ./three_man_moves_fast.bend as F
import ./move_exact.bend as E

# Test one proposed continuation without building the other moves.
def collect(u: Unit, r: P.Row, t: P.Rows) -> P.Rows: r <> t

def collected(+xs: P.Rows) -> {P.fold(~Unit,~P.Rows,~collect,Unit{},xs,[]) == xs : P.Rows}:
  match xs:
    case Nil{}: {==}
    case +r <> +t:
      Equal.cong(P.Rows,P.Rows,v => r <> v,P.fold(~Unit,~P.Rows,~collect,Unit{},t,[]),t,collected(t))

def attempt(on: Bool, +t: B.Board, w: Bool, r: U32, ep: U32, h: Nat, +a: U32, b: U32, k: C.KindOfMan, z: U32, dest: C.Cell) -> P.Rows:
  match on:
    case True{}: P.push(~Unit,~P.Rows,~collect,Unit{},H.lift(t,a),t,w,r,ep,h,a,b,k,z,dest,[])
    case False{}: []

def pushed(+t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +z: U32, +dest: C.Cell) ->
    {attempt(True{},t,w,r,ep,h,a,b,k,z,dest) == P.attempt(t,w,r,ep,h,a,b,k,z,dest) : P.Rows}:
  +xs = P.attempt(t,w,r,ep,h,a,b,k,z,dest)
  +ok = P.geometry(t,r,w,ep,a,b,z,k)
  Equal.trans(P.Rows,attempt(True{},t,w,r,ep,h,a,b,k,z,dest),P.fold(~Unit,~P.Rows,~collect,Unit{},xs,[]),xs,
    P.emitted(~Unit,~P.Rows,~collect,Unit{},ok,t,w,r,h,a,b,z,k,dest,[]),collected(xs))

def gate(+inside: Bool, +w: Bool, color: Bool, dest: C.Cell) -> Bool:
  inside && (Bool.not(Bool.xor(w, color)) && C.target_ok(w, dest))

def try_move(inside: Bool, +t: B.Board, +w: Bool, r: U32, ep: U32, h: Nat, a: U32, +b: U32, z: U32, c: C.Cell) -> P.Rows:
  match c:
    case C.Vacant{}: []
    case C.Man{color, k}:
      +dest = B.at(t, b)
      attempt(gate(inside, w, color, dest), t, w, r, ep, h, a, b, k, z, dest)

def play(p: P.Position, m: C.Move) -> P.Rows:
  match p m:
    case P.Pos{+t, w, r, ep, h} C.Step{+a, +b, z}:
      try_move(U32.is_lt(a, 64) && U32.is_lt(b, 64), t, w, r, ep, h, a, b, z, B.at(t, a))

def attempted(+on: Bool, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +z: U32) ->
    {P.dense(attempt(on, t, w, r, ep, h, a, b, k, z, B.at(t, b))) == F.attempt(on, B.expand(t), w, r, ep, h, a, b, k, z) : E.Rows}:
  match on:
    case False{}: {==}
    case True{}:
      +d = B.at(t,b)
      %Equal.sym(P.Rows,attempt(on,t,w,r,ep,h,a,b,k,z,d),P.attempt(t,w,r,ep,h,a,b,k,z,d),pushed(t,w,r,ep,h,a,b,k,z,d)) :
        {P.dense(_) == F.attempt(on,B.expand(t),w,r,ep,h,a,b,k,z) : E.Rows}
      P.attempt_exact(t, w, r, ep, h, a, b, k, z)

def tried(+on: Bool, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +z: U32, +c: C.Cell) ->
    {P.dense(try_move(on, t, w, r, ep, h, a, b, z, c)) == F.choose_row(on, B.expand(t), w, r, ep, h, a, b, z, c) : E.Rows}:
  match on c:
    case False{} C.Vacant{}: {==}
    case True{} C.Vacant{}: {==}
    case +inside C.Man{+color, +k}:
      +p = B.expand(t)
      +v = B.at(t, b)
      +lhs = P.dense(try_move(inside, t, w, r, ep, h, a, b, z, c))
      %F.gate_exact(inside, p, w, r, ep, h, a, b, k, color, z) : {lhs == _ : E.Rows}
      %B.at_exact(t, b) : {lhs == F.attempt(gate(inside, w, color, _), p, w, r, ep, h, a, b, k, z) : E.Rows}
      attempted(gate(inside, w, color, v), t, w, r, ep, h, a, b, k, z)

def chosen(+on: Bool, +t: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +z: U32) ->
    {F.choose_row(on, t, w, r, ep, h, a, b, z, C.at(t, a)) == C.on_board(on, t, w, r, ep, h, a, b, z) : E.Rows}:
  match on:
    case False{}: {==}
    case True{}: F.candidate_exact(t, w, r, ep, h, a, b, z, C.at(t, a))

def exact(+p: P.Position, +m: C.Move) ->
    {P.dense(play(p, m)) == C.reference(P.expand(p), m) : E.Rows}:
  match p m:
    case P.Pos{+t, +w, +r, +ep, +h} C.Step{+a, +b, +z}:
      +inside = U32.is_lt(a, 64) && U32.is_lt(b, 64)
      %chosen(inside, B.expand(t), w, r, ep, h, a, b, z) : {P.dense(play(p, m)) == _ : E.Rows}
      %B.at_exact(t, a) : {P.dense(play(p, m)) == F.choose_row(inside, B.expand(t), w, r, ep, h, a, b, z, _) : E.Rows}
      tried(inside, t, w, r, ep, h, a, b, z, B.at(t, a))

def safe(+on: Bool, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +z: U32, +dest: C.Cell) ->
    Prev.All(attempt(on, t, w, r, ep, h, a, b, k, z, dest)):
  match on:
    case True{}:
      %Equal.sym(P.Rows,attempt(on,t,w,r,ep,h,a,b,k,z,dest),P.attempt(t,w,r,ep,h,a,b,k,z,dest),pushed(t,w,r,ep,h,a,b,k,z,dest)) :
        Prev.All(_)
      Prev.attempt(t, w, r, ep, h, a, b, k, z, dest)
    case False{}: Unit{}

def tried_safe(+on: Bool, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +z: U32, +c: C.Cell) ->
    Prev.All(try_move(on, t, w, r, ep, h, a, b, z, c)):
  match c:
    case C.Vacant{}: Unit{}
    case C.Man{+color, +k}: safe(gate(on, w, color, B.at(t, b)), t, w, r, ep, h, a, b, k, z, B.at(t, b))

def legal(+p: P.Position, +m: C.Move) -> Prev.All(play(p, m)):
  match p m:
    case P.Pos{+t, +w, +r, +ep, +h} C.Step{+a, +b, +z}:
      tried_safe(U32.is_lt(a, 64) && U32.is_lt(b, 64), t, w, r, ep, h, a, b, z, B.at(t, a))

def included(+p: C.Position, +m: C.Move) ->
    {L.for_move(m, F.all_moves(p)) == C.reference(p, m) : E.Rows}:
  %Equal.sym(E.Rows, F.all_moves(p), E.moves_to(p, 64n), F.reference(p)) :
    {L.for_move(m, _) == C.reference(p, m) : E.Rows}
  E.exact(p, m)
