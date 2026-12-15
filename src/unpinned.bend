import Base
import ../laws/move_rules.bend as C
import ./officer_safety.bend as Officer
import ./sparse_board.bend as B
import ./fixed_board.bend as F
import ./fixed_move.bend as H
import ./fixed_safety.bend as Check
import ./sparse_safety.bend as Safe

def remaining(start: H.Cleared) -> H.Board:
  match start:
    case H.Slots{s}: H.Inline{F.room(~F.Slot<F.Slot<Nat>>, ~F.extra2, s)}
    case H.Full{t}: H.General{t}

def unchanged(+s: F.Three) -> {H.cells(remaining(H.Slots{s})) == F.as3(s) : B.Board}:
  F.grown(~F.Slot<F.Slot<Nat>>, ~F.as2, ~F.extra2, s, +r =>
    F.grown(~F.Slot<Nat>, ~F.as1, ~F.extra1, r, +v => F.grow_one(v)))

def board(t: H.Board) -> C.Board: B.expand(H.cells(t))

def placed(+start: H.Cleared, +w: Bool, +k: C.KindOfMan, +b: U32) ->
    {board(H.land(start, b, C.Man{w, k})) == C.put(board(remaining(start)), b, C.Man{w, k}) : C.Board}:
  match start:
    case H.Full{+t}: B.put_exact(t, b, C.Man{w, k})
    case H.Slots{+s}:
      %Equal.sym(B.Board, H.cells(remaining(start)), F.as3(s), unchanged(s)) :
        {board(H.land(start, b, C.Man{w, k})) == C.put(B.expand(_), b, C.Man{w, k}) : C.Board}
      F.fourth(s, U32.to_nat(b), w, k)

def exact(+t: H.Board, +w: Bool) -> {Check.safe(t, w) == C.king_safe(64n, board(t), w) : Bool}:
  Equal.trans(Bool, Check.safe(t, w), Safe.safe(board(t), w), C.king_safe(64n, board(t), w), Check.safe_exact(t, w), Safe.safe_exact(board(t), w))

def safe(+start: H.Cleared, +w: Bool, +k: C.KindOfMan, +b: U32,
         other: {C.is_king(k) == False{} : Bool}, ok: {Check.safe(remaining(start), w) == True{} : Bool}) ->
    {Check.safe(H.land(start, b, C.Man{w, k}), w) == True{} : Bool}:
  +t = remaining(start)
  +q = H.land(start, b, C.Man{w, k})
  +p = board(t)
  +u = C.put(p, b, C.Man{w, k})
  %Equal.sym(Bool, Check.safe(q, w), C.king_safe(64n, board(q), w), exact(q, w)) : {_ == True{} : Bool}
  %Equal.sym(C.Board, board(q), u, placed(start, w, k, b)) : {C.king_safe(64n, _, w) == True{} : Bool}
  Officer.safe(64n, p, U32.to_nat(b), w, k, other, Equal.trans(Bool, C.king_safe(64n, p, w), Check.safe(t, w), True{},
    Equal.sym(Bool, Check.safe(t, w), C.king_safe(64n, p, w), exact(t, w)), ok))

# Castling changes a second square, and en passant removes a second man.
# Both use the ordinary per-destination check. For a normal king step
# the threat scan itself checks for any remaining friendly kings.
def free(start: H.Cleared, w: Bool, k: C.KindOfMan) -> Bool:
  match k:
    case C.Pawn{}: False{}
    case C.King{}: True{}
    case _: Check.safe(remaining(start), w)

def king(+start: H.Cleared, +w: Bool, +b: U32,
         ok: {Check.safe(remaining(start), w) == True{} : Bool},
         free: {Bool.not(C.attacked(board(remaining(start)), 64n, Bool.not(w), b)) == True{} : Bool}) ->
    {Check.safe(H.land(start, b, C.Man{w, C.King{}}), w) == True{} : Bool}:
  +t = remaining(start)
  +q = H.land(start, b, C.Man{w, C.King{}})
  +p = board(t)
  +u = C.put(p, b, C.Man{w, C.King{}})
  %Equal.sym(Bool, Check.safe(q, w), C.king_safe(64n, board(q), w), exact(q, w)) : {_ == True{} : Bool}
  %Equal.sym(C.Board, board(q), u, placed(start, w, C.King{}, b)) : {C.king_safe(64n, _, w) == True{} : Bool}
  Officer.royal(64n, p, b, w, free, Equal.trans(Bool, C.king_safe(64n, p, w), Check.safe(t, w), True{},
    Equal.sym(Bool, Check.safe(t, w), C.king_safe(64n, p, w), exact(t, w)), ok))
