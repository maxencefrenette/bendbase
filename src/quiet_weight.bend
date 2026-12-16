import Base
import ../laws/move_rules.bend as C
import ./material_weight.bend as W
import ./mapped_board.bend as B
import ./board_symmetry.bend as S
import ./square_range.bend as R
import ./king_safety.bend as K
import ./four_man_material.bend as M
import ./four_man_index.bend as I
import ./pawn_index.bend as P
import ./pawn_value.bend as V
import ./quiet_board.bend as Shift

# Prove the minimum material directly from the destination squares.
# A pawn alone weighs three. A pair of officers weighs at least two
# when their squares are different. Neither test needs a child board.
def reflexive(+n: Nat) -> {Nat.is_eq(n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n++d: reflexive(d)

def read(+t: C.Board, +i: U32, +c: C.Cell, full: B.Full(t), on: R.inside(i)) ->
    {C.at(C.put(t,i,c),i) == c : C.Cell}:
  %reflexive(U32.to_nat(i)) :
    {C.at(C.put(t,i,c),i) == Bool.pick(C.Cell,_,c,C.at(t,i)) : C.Cell}
  B.read_at(t,i,i,c,full,on)

def one(+t: C.Board, +i: U32, +c: C.Cell, full: B.Full(t), on: R.inside(i)) ->
    W.Le(W.weight(c), W.board(C.put(t,i,c))):
  +u = C.put(t,i,c)
  %read(t,i,c,full,on) : W.Le(W.weight(_),W.board(u))
  W.lost(u,U32.to_nat(i))

def earlier(+t: C.Board, +i: U32, +j: U32, +c: C.Cell, +d: C.Cell, +full: B.Full(t), +a: R.inside(i), +b: R.inside(j),
    diff: {Bool.not(S.same_index(j,i)) == True{} : Bool}) ->
    W.Le(W.weight(c),W.board(C.put(C.put(C.put(t,i,c),j,d),j,C.Vacant{}))):
  +s = C.put(t,i,c)
  +u = C.put(s,j,C.Vacant{})
  %Equal.sym(C.Board,C.put(C.put(s,j,d),j,C.Vacant{}),u,Shift.overwrite(s,U32.to_nat(j),d,C.Vacant{})) : W.Le(W.weight(c),W.board(_))
  %read(t,i,c,full,a) : W.Le(W.weight(_),W.board(u))
  %K.not_true(S.same_index(j,i),diff) :
    W.Le(W.weight(Bool.pick(C.Cell,_,C.Vacant{},C.at(s,i))),W.board(u))
  %B.read_at(s,j,i,C.Vacant{},B.updated(t,i,c,full),b) : W.Le(W.weight(_),W.board(u))
  W.lost(u,U32.to_nat(i))

def separate(+i: U32, +j: U32) -> Bool:
  U32.is_lt(i,64) && U32.is_lt(j,64) && Bool.not(S.same_index(j,i))

def two(+t: C.Board, +i: U32, +j: U32, +c: C.Cell, +d: C.Cell, +full: B.Full(t),
    +yes: {separate(i,j) == True{} : Bool}) ->
    W.Le(Nat.add(W.weight(d),W.weight(c)),W.board(C.put(C.put(t,i,c),j,d))):
  +s = C.put(t,i,c)
  +u = C.put(s,j,d)
  +on = U32.is_lt(i,64) && U32.is_lt(j,64)
  +diff = Bool.not(S.same_index(j,i))
  +inboard = K.and_left(on,diff,yes)
  +a = K.and_left(U32.is_lt(i,64),U32.is_lt(j,64),inboard)
  +b = K.and_right(U32.is_lt(i,64),U32.is_lt(j,64),inboard)
  +before = W.board(C.put(u,j,C.Vacant{}))
  +lower = earlier(t,i,j,c,d,full,a,b,K.and_right(on,diff,yes))
  +after = W.weight(C.at(u,j))
  %read(s,j,d,B.updated(t,i,c,full),b) :
    W.Le(Nat.add(W.weight(_),W.weight(c)),W.board(u))
  W.trans(Nat.add(after,W.weight(c)),Nat.add(after,before),W.board(u),
    W.plus_le(after,W.weight(c),before,lower),W.write(u,U32.to_nat(j),C.Vacant{}))

def enough(+n: Nat, low: W.Le(2n,n)) -> {Bool.not(W.single(n)) == True{} : Bool}:
  match n:
    case 0n: Empty.absurd({False{} == True{} : Bool},low)
    case 1n+0n: Empty.absurd({False{} == True{} : Bool},low)
    case 2n+_: {==}

def pawn(+n: Nat, low: W.Le(3n,n)) -> {Bool.not(V.legacy(n)) == True{} : Bool}:
  match n:
    case 0n: Empty.absurd({False{} == True{} : Bool},low)
    case 1n+0n: Empty.absurd({False{} == True{} : Bool},low)
    case 2n+0n: Empty.absurd({False{} == True{} : Bool},low)
    case 3n+_: {==}

def unit(+p: M.Piece) -> {W.kind(M.kind(p)) == 1n : Nat}:
  match p:
    case M.Knight{}: {==}
    case M.Bishop{}: {==}
    case M.Rook{}: {==}
    case M.Queen{}: {==}

def pair_size(+p: M.Pairing) -> {Nat.add(W.kind(I.second_kind(p)),W.kind(I.first_kind(p))) == 2n : Nat}:
  match p:
    case M.Apart{+a,+b}:
      %Equal.sym(Nat,W.kind(M.kind(b)),1n,unit(b)) : {Nat.add(_,W.kind(M.kind(a))) == 2n : Nat}
      Equal.cong(Nat,Nat,n => 1n+n,W.kind(M.kind(a)),1n,unit(a))
    case M.Together{+a,+b}:
      %Equal.sym(Nat,W.kind(M.kind(b)),1n,unit(b)) : {Nat.add(_,W.kind(M.kind(a))) == 2n : Nat}
      Equal.cong(Nat,Nat,n => 1n+n,W.kind(M.kind(a)),1n,unit(a))

def officers(+p: M.Pairing, +w: Bool, +raw: U32, +x: U32, +y: U32, ok: {separate(x,y) == True{} : Bool}) ->
    {Bool.not(W.single(W.board(Shift.slots(raw,x,y,w,I.first_kind(p),I.second_color(p,w),I.second_kind(p))))) == True{} : Bool}:
  +a = {C.Man{w,I.first_kind(p)} : C.Cell}
  +b = {C.Man{I.second_color(p,w),I.second_kind(p)} : C.Cell}
  +n = W.board(C.put(C.put(P.kings(raw),x,a),y,b))
  enough(n,W.lower(Nat.add(W.weight(b),W.weight(a)),2n,n,pair_size(p),
    two(P.kings(raw),x,y,a,b,Shift.full(raw),ok)))

def placed(s: P.Layout, raw: U32) -> Bool:
  match s:
    case P.Solo{_,i}: U32.is_lt(i,64)
    case P.WithPiece{_,i,_,_}: separate(i,I.square(raw,13n))
    case P.WithPawn{_,i,_,j}: separate(i,j)

def pawns(+s: P.Layout, +raw: U32, ok: {placed(s,raw) == True{} : Bool}) ->
    {Bool.not(V.legacy(W.board(P.extras(s,P.kings(raw),raw)))) == True{} : Bool}:
  match s:
    case P.Solo{+w,+i}:
      +n = W.board(P.extras(s,P.kings(raw),raw))
      pawn(n,one(P.kings(raw),i,C.Man{w,C.Pawn{}},Shift.full(raw),ok))
    case P.WithPiece{+w,+i,+v,+k}:
      +n = W.board(P.extras(s,P.kings(raw),raw))
      +d = W.kind(M.kind(k))
      pawn(n,W.trans(3n,Nat.add(d,3n),n,W.allowance(d,3n),
        two(P.kings(raw),i,I.square(raw,13n),C.Man{w,C.Pawn{}},C.Man{v,M.kind(k)},Shift.full(raw),ok)))
    case P.WithPawn{+w,+i,+v,+j}:
      +n = W.board(P.extras(s,P.kings(raw),raw))
      pawn(n,W.trans(3n,6n,n,W.allowance(3n,3n),
        two(P.kings(raw),i,j,C.Man{w,C.Pawn{}},C.Man{v,C.Pawn{}},Shift.full(raw),ok)))
