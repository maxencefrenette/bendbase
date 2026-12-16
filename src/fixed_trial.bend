import Base
import ../laws/move_rules.bend as C
import ./fixed_board.bend as F
import ./fixed_move.bend as H
import ./fixed_parent.bend as Parent
import ./fixed_safety.bend as Check
import ./board_safety.bend as Safety
import ./board_attacks.bend as Dense
import ./sparse_attacks.bend as A
import ./sparse_board.bend as B
import ./sparse_moves.bend as P
import ./single_move.bend as Trial

# Check a suggested capture or pawn push in the same four slots as its
# parent. Only castling requires the full sparse-board test.
def at(t: F.Four, s: U32) -> C.Cell: Parent.read(False{},t,s)

def exact(+t: F.Four, +s: U32) -> {at(t,s) == B.at(F.as4(t),s) : C.Cell}:
  Parent.read_exact(False{},t,s)

def pawn_step(+t: F.Four, +w: Bool, ep: U32, +a: U32, +b: U32) -> Bool:
  P.legal_pawn(w,ep,a,b,C.vacant(at(t,b)),Check.line(P.double(w,a,b),t,a,b),at(t,C.beside(a,b)))

def pawn_exact(+t: F.Four, +w: Bool, +ep: U32, +a: U32, +b: U32) ->
    {pawn_step(t,w,ep,a,b) == P.pawn_step(F.as4(t),w,ep,a,b) : Bool}:
  +x = F.as4(t)
  +d = P.double(w,a,b)
  +u = C.beside(a,b)
  %exact(t,b) : {pawn_step(t,w,ep,a,b) == P.legal_pawn(w,ep,a,b,C.vacant(_),Safety.line(d,x,a,b),B.at(x,u)) : Bool}
  %exact(t,u) : {pawn_step(t,w,ep,a,b) == P.legal_pawn(w,ep,a,b,C.vacant(at(t,b)),Safety.line(d,x,a,b),_) : Bool}
  %Check.line_exact(d,t,a,b) : {pawn_step(t,w,ep,a,b) == P.legal_pawn(w,ep,a,b,C.vacant(at(t,b)),_,at(t,u)) : Bool}
  {==}

def pawn(on: Bool, t: F.Four, w: Bool, ep: U32, a: U32, b: U32) -> Bool:
  match on:
    case False{}: False{}
    case True{}: pawn_step(t,w,ep,a,b)

def promoted(+on: Bool, +t: F.Four, +w: Bool, +ep: U32, +a: U32, +b: U32) ->
    {pawn(on,t,w,ep,a,b) == P.pawn(on,F.as4(t),w,ep,a,b) : Bool}:
  match on:
    case False{}: {==}
    case True{}: pawn_exact(t,w,ep,a,b)

def castle(on: Bool, t: F.Four, r: U32, w: Bool, a: U32, b: U32) -> Bool:
  match on:
    case False{}: False{}
    case True{}: P.castle(True{},F.as4(t),r,w,a,b)

def castled(+on: Bool, +t: F.Four, +r: U32, +w: Bool, +a: U32, +b: U32) ->
    {castle(on,t,r,w,a,b) == P.castle(on,F.as4(t),r,w,a,b) : Bool}:
  match on:
    case False{}: {==}
    case True{}: {==}

def geometry(t: F.Four, +r: U32, +w: Bool, ep: U32, +a: U32, +b: U32, z: U32, k: C.KindOfMan) -> Bool:
  match k:
    case C.Pawn{}: pawn(Dense.promotion(w,b,z),t,w,ep,a,b)
    case C.King{}: U32.is_eq(z,0) && (A.attack([],w,C.King{},a,b) || castle(Dense.home_path(w,a,b,r),t,r,w,a,b))
    case other: U32.is_eq(z,0) && Check.attack(t,w,other,a,b)

def attack(+t: F.Four, +w: Bool, +a: U32, +b: U32, +z: U32, +k: C.KindOfMan) ->
    {U32.is_eq(z,0) && Check.attack(t,w,k,a,b) == U32.is_eq(z,0) && Safety.attack(F.as4(t),w,k,a,b) : Bool}:
  %Check.attacks(True{},t,w,k,a,b) : {U32.is_eq(z,0) && Check.attack(t,w,k,a,b) == U32.is_eq(z,0) && _ : Bool}
  {==}

def geometry_exact(+t: F.Four, +r: U32, +w: Bool, +ep: U32, +a: U32, +b: U32, +z: U32, +k: C.KindOfMan) ->
    {geometry(t,r,w,ep,a,b,z,k) == P.geometry(F.as4(t),r,w,ep,a,b,z,k) : Bool}:
  match k:
    case C.Pawn{}: promoted(Dense.promotion(w,b,z),t,w,ep,a,b)
    case C.King{}:
      %castled(Dense.home_path(w,a,b,r),t,r,w,a,b) :
        {geometry(t,r,w,ep,a,b,z,k) == U32.is_eq(z,0) && (A.attack([],w,C.King{},a,b) || _) : Bool}
      {==}
    case C.Bishop{}: attack(t,w,a,b,z,k)
    case C.Rook{}: attack(t,w,a,b,z,k)
    case C.Knight{}: attack(t,w,a,b,z,k)
    case C.Queen{}: attack(t,w,a,b,z,k)

def Answer() -> Data: Maybe<&2,P.Row>

def rows(x: Answer) -> P.Rows:
  match x:
    case Some{r}: [r]
    case None{}: []

def found(u: Unit, row: P.Row, unused: Answer) -> Answer: Some{row}

def kept(+ok: Bool, +row: P.Row) -> {rows(P.keep(~Unit,~Answer,~found,Unit{},ok,row,None{})) ==
    P.keep(~Unit,~P.Rows,~Trial.collect,Unit{},ok,row,[]) : P.Rows}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def accepted(+row: P.Row, +w: Bool) -> {rows(P.include(~Unit,~Answer,~found,Unit{},row,w,None{})) ==
    P.include(~Unit,~P.Rows,~Trial.collect,Unit{},row,w,[]) : P.Rows}:
  match row:
    case P.Played{_,P.Child{+t,_,_,_,_},_}: kept(Check.safe(t,w),row)

def emitted(+start: H.Cleared, +ok: Bool, +w: Bool, +r: U32, +a: U32, +b: U32, +z: U32, +k: C.KindOfMan, +d: C.Cell) ->
    {rows(P.emit(~Unit,~Answer,~found,Unit{},start,ok,w,r,0n,a,b,z,k,d,None{})) ==
      P.emit(~Unit,~P.Rows,~Trial.collect,Unit{},start,ok,w,r,0n,a,b,z,k,d,[]) : P.Rows}:
  match ok:
    case False{}: {==}
    case True{}: accepted(P.make(start,w,r,0n,a,b,z,k,d),w)

def attempt(on: Bool, +t: F.Four, +w: Bool, +r: U32, ep: U32, +a: U32, +b: U32, +z: U32, +k: C.KindOfMan, d: C.Cell) -> Answer:
  match on:
    case False{}: None{}
    case True{}: P.emit(~Unit,~Answer,~found,Unit{},Parent.lift(t,a),geometry(t,r,w,ep,a,b,z,k),w,r,0n,a,b,z,k,d,None{})

def attempted(+on: Bool, +t: F.Four, +w: Bool, +r: U32, +ep: U32, +a: U32, +b: U32, +z: U32, +k: C.KindOfMan, +d: C.Cell) ->
    {rows(attempt(on,t,w,r,ep,a,b,z,k,d)) == Trial.attempt(on,F.as4(t),w,r,ep,0n,a,b,k,z,d) : P.Rows}:
  match on:
    case False{}: {==}
    case True{}:
      +s = Parent.lift(t,a)
      +x = rows(attempt(on,t,w,r,ep,a,b,z,k,d))
      %Parent.lifted(t,a) :
        {x == P.emit(~Unit,~P.Rows,~Trial.collect,Unit{},_,P.geometry(F.as4(t),r,w,ep,a,b,z,k),w,r,0n,a,b,z,k,d,[]) : P.Rows}
      %geometry_exact(t,r,w,ep,a,b,z,k) :
        {x == P.emit(~Unit,~P.Rows,~Trial.collect,Unit{},s,_,w,r,0n,a,b,z,k,d,[]) : P.Rows}
      emitted(s,geometry(t,r,w,ep,a,b,z,k),w,r,a,b,z,k,d)

def try_move(inside: Bool, +t: F.Four, +w: Bool, r: U32, ep: U32, a: U32, +b: U32, z: U32, c: C.Cell) -> Answer:
  match c:
    case C.Vacant{}: None{}
    case C.Man{color,k}:
      +dest = at(t,b)
      attempt(Trial.gate(inside,w,color,dest),t,w,r,ep,a,b,z,k,dest)

def tried(+inside: Bool, +t: F.Four, +w: Bool, +r: U32, +ep: U32, +a: U32, +b: U32, +z: U32, +c: C.Cell) ->
    {rows(try_move(inside,t,w,r,ep,a,b,z,c)) == Trial.try_move(inside,F.as4(t),w,r,ep,0n,a,b,z,c) : P.Rows}:
  match c:
    case C.Vacant{}: {==}
    case C.Man{+color,+k}:
      %exact(t,b) :
        {rows(try_move(inside,t,w,r,ep,a,b,z,c)) == Trial.attempt(Trial.gate(inside,w,color,_),F.as4(t),w,r,ep,0n,a,b,k,z,_) : P.Rows}
      attempted(Trial.gate(inside,w,color,at(t,b)),t,w,r,ep,a,b,z,k,at(t,b))

def play(q: F.Target, m: C.Move) -> Answer:
  match q m:
    case F.Target{+t,w,r,ep} C.Step{+a,+b,z}:
      try_move(U32.is_lt(a,64) && U32.is_lt(b,64),t,w,r,ep,a,b,z,at(t,a))

def played(+q: F.Target, +m: C.Move) -> {rows(play(q,m)) == Trial.play(P.sparse(q),m) : P.Rows}:
  match q m:
    case F.Target{+t,+w,+r,+ep} C.Step{+a,+b,+z}:
      +on = U32.is_lt(a,64) && U32.is_lt(b,64)
      %exact(t,a) : {rows(play(q,m)) == Trial.try_move(on,F.as4(t),w,r,ep,0n,a,b,z,_) : P.Rows}
      tried(on,t,w,r,ep,a,b,z,at(t,a))
