import Base
import ../laws/material.bend as Material
import ../laws/laws.bend as L
import ../laws/move_rules.bend as C
import ./king_safety.bend as K
import ./sparse_board.bend as B
import ./sparse_moves.bend as P
import ./fixed_move.bend as H
import ./fixed_safety.bend as Check
import ./board_safety.bend as Board
import ./sparse_safety.bend as Safe
import ./three_man_graph.bend as G
import ./three_man_index.bend as Index
import ./occupied_squares.bend as O

# A legal move cannot leave the moving king in check. The laws impose
# the same condition on the side which just moved at a probe root.
def safe(p: C.Position) -> Bool:
  match p:
    case C.Pos{b, w, _, _, _}: Safe.safe(b, Bool.not(w))

def required(+p: C.Position, ok: {L.admissible(p) == True{} : Bool}) -> {safe(p) == True{} : Bool}:
  match p:
    case C.Pos{+b, +w, _, _, _}:
      +size = Nat.is_eq(List.length(&2, C.Cell, b), 64n)
      +white = Nat.is_eq(Material.king_count(True{}, b), 1n)
      +black = Nat.is_eq(Material.king_count(False{}, b), 1n)
      %Equal.sym(Bool, Safe.safe(b, Bool.not(w)), C.king_safe(64n, b, Bool.not(w)), Safe.safe_exact(b, Bool.not(w))) :
        {_ == True{} : Bool}
      K.and_right(((size && white) && black) && Material.pawn_ranks(b, 0), C.king_safe(64n, b, Bool.not(w)), ok)

def sparse(p: P.Position) -> Bool:
  match p:
    case P.Pos{b, w, _, _, _}: Board.safe(b, Bool.not(w))

def sparse_exact(+p: P.Position) -> {sparse(p) == safe(P.expand(p)) : Bool}:
  match p:
    case P.Pos{+b, +w, _, _, _}:
      Board.safe_exact(b, Bool.not(w))

def child(q: P.Child) -> Bool:
  safe(G.clocked(P.expand(P.position(q)), 0n))

def legal(r: P.Row) -> Bool:
  match r:
    case P.Played{_, q, _}: child(q)

def All(xs: P.Rows) -> Data:
  match xs:
    case Nil{}: Unit
    case r <> tail: Sigma<&2, &2, {legal(r) == True{} : Bool}, _ => All(tail)>

def single(+r: P.Row, +on: Bool, yes: {legal(r) == on : Bool}) ->
    All(P.guard(on, u => [r])):
  match on:
    case False{}: Unit{}
    case True{}: (yes, Unit{})

def protected(+b: H.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat) ->
    {child(P.Child{b, Bool.not(w), r, ep, h}) == Check.safe(b, w) : Bool}:
  +t = B.expand(H.cells(b))
  %Equal.sym(Bool, Bool.not(Bool.not(w)), w, K.double_not(w)) :
    {Safe.safe(t, _) == Check.safe(b, w) : Bool}
  Equal.sym(Bool, Check.safe(b, w), Safe.safe(t, w), Check.safe_exact(b, w))

def accepted(+w: Bool, +move: C.Move, +b: H.Board, +r: U32, +ep: U32, +h: Nat, +z: Bool) ->
    All(P.safe(P.Played{move, P.Child{b, Bool.not(w), r, ep, h}, z}, w)):
  single(P.Played{move, P.Child{b, Bool.not(w), r, ep, h}, z}, Check.safe(b, w), protected(b, w, r, ep, h))

def guarded(+on: Bool, +r: P.Row, +w: Bool, yes: All(P.safe(r, w))) ->
    All(P.guard(on, u => P.safe(r, w))):
  match on:
    case False{}: Unit{}
    case True{}: yes

def attempt(+t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +z: U32, +dest: C.Cell) ->
    All(P.attempt(t, w, r, ep, h, a, b, k, z, dest)):
  +zero = C.is_pawn(k) || Bool.not(C.vacant(dest))
  +e = C.choose(C.is_pawn(k) && C.advance(w, a, b, 2), ((a + b) / 2 : U32), 64)
  +lost = (C.choose(C.is_king(k), C.choose(w, 3, 12), 0) .|. C.rook_bit(a) .|. C.rook_bit(b) : U32)
  guarded(P.geometry(t, r, w, ep, a, b, z, k), P.play(t, w, r, h, a, b, z, k, dest), w,
    accepted(w, C.Step{a, b, z}, P.after(t, w, k, a, b, z, dest), U32.and(r, U32.not(lost)), e, C.next_clock(h, zero), zero))

def joined(+xs: P.Rows, +ys: P.Rows, a: All(xs), b: All(ys)) -> All(P.append(xs, ys)):
  match xs:
    case Nil{}: b
    case _ <> +tail:
      (first, rest) = a
      (first, joined(tail, ys, rest, b))

def codes(+n: Nat, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +dest: C.Cell) ->
    All(P.codes(n, t, w, r, ep, h, a, b, k, dest)):
  match n:
    case 0n: Unit{}
    case 1n++i:
      +z = U32.from_nat(i)
      joined(P.attempt(t, w, r, ep, h, a, b, k, z, dest), P.codes(i, t, w, r, ep, h, a, b, k, dest),
        attempt(t, w, r, ep, h, a, b, k, z, dest), codes(i, t, w, r, ep, h, a, b, k, dest))

def target(+on: Bool, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +dest: C.Cell) ->
    All(P.target(on, t, w, r, ep, h, a, b, k, dest)):
  match on k:
    case False{} _: Unit{}
    case True{} C.Pawn{}: codes(5n, t, w, r, ep, h, a, b, k, dest)
    case True{} C.King{}: codes(1n, t, w, r, ep, h, a, b, k, dest)
    case True{} C.Queen{}: codes(1n, t, w, r, ep, h, a, b, k, dest)
    case True{} C.Rook{}: codes(1n, t, w, r, ep, h, a, b, k, dest)
    case True{} C.Bishop{}: codes(1n, t, w, r, ep, h, a, b, k, dest)
    case True{} C.Knight{}: codes(1n, t, w, r, ep, h, a, b, k, dest)

def dests(+n: Nat, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +color: Bool, +k: C.KindOfMan) ->
    All(P.dests(n, t, w, r, ep, h, a, color, k)):
  match n:
    case 0n: Unit{}
    case 1n++i:
      +b = U32.from_nat(i)
      +dest = B.at(t, b)
      +on = (U32.is_lt(a, 64) && U32.is_lt(b, 64)) && (Bool.not(Bool.xor(w, color)) && C.target_ok(w, dest))
      joined(P.target(on, t, w, r, ep, h, a, b, k, dest), P.dests(i, t, w, r, ep, h, a, color, k),
        target(on, t, w, r, ep, h, a, b, k, dest), dests(i, t, w, r, ep, h, a, color, k))

def own(+n: Nat, +on: Bool, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat, +a: U32, +color: Bool, +k: C.KindOfMan, +tail: P.Rows, good: All(tail)) ->
    All(P.own(n, on, t, w, r, ep, h, a, color, k, tail)):
  match on:
    case False{}: good
    case True{}: joined(P.dests(n, t, w, r, ep, h, a, color, k), tail, dests(n, t, w, r, ep, h, a, color, k), good)

def men(+xs: O.Men, +t: B.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat) -> All(P.from_men(xs, t, w, r, ep, h)):
  match xs:
    case Nil{}: Unit{}
    case O.Man{+a, +color, +k} <> +rest:
      own(64n, Bool.not(Bool.xor(w, color)), t, w, r, ep, h, a, color, k, P.from_men(rest, t, w, r, ep, h), men(rest, t, w, r, ep, h))

def rows(+p: P.Position) -> All(P.rows(p)):
  match p:
    case P.Pos{+t, +w, +r, +ep, +h}: men(B.men(t), t, w, r, ep, h)

# A successful round trip to an address preserves the moving king's safety.
def roundtrip(+q: P.Child, +p: C.Position, ok: {child(q) == True{} : Bool},
    same: {Index.same_position(G.clocked(P.expand(P.position(q)), 0n), p) == True{} : Bool}) ->
    {safe(p) == True{} : Bool}:
  +v = G.clocked(P.expand(P.position(q)), 0n)
  %Index.positions_agree(v, p, same) : {safe(_) == True{} : Bool}
  ok
