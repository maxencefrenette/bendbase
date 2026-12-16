import Base
import ../laws/move_rules.bend as C
import ./ray_masks.bend as M
import ./fixed_board.bend as F
import ./fixed_move.bend as H
import ./fixed_safety.bend as Safety
import ./fixed_trial.bend as Trial
import ./fixed_parent.bend as Parent
import ./empty_target.bend as EmptyTarget
import ./move_targets.bend as T
import ./sparse_moves.bend as P
import ./sparse_board.bend as B
import ./occupied_squares.bend as Sites
import ./board_safety.bend as Board
import ./unpinned.bend as Pin
import ./king_threats.bend as Threats

def clear(short: Maybe<&2,Bool>, t: F.Four, a: U32, b: U32) -> Bool:
  match short:
    case Some{x}: x
    case None{}: Safety.line(True{},t,a,b)

def cleared(+short: Maybe<&2,Bool>, +t: F.Four, +a: U32, +b: U32) ->
    {clear(short,t,a,b) == M.choose(short,F.as4(t),a,b) : Bool}:
  match short:
    case Some{_}: {==}
    case None{}: Safety.line_exact(True{},t,a,b)

def path(t: F.Four, k: C.KindOfMan, a: U32, b: U32, ray: Maybe<&2,M.Mask>, o: M.Occupancy) -> Bool:
  match k:
    case C.Knight{}: True{}
    case _: clear(M.fast(ray,o),t,a,b)

def path_exact(+t: F.Four, +k: C.KindOfMan, +a: U32, +b: U32, +ray: Maybe<&2,M.Mask>, +o: M.Occupancy) ->
    {path(t,k,a,b,ray,o) == P.path(F.as4(t),k,a,b,ray,o) : Bool}:
  match k:
    case C.Knight{}: {==}
    case C.Pawn{}: cleared(M.fast(ray,o),t,a,b)
    case C.King{}: cleared(M.fast(ray,o),t,a,b)
    case C.Queen{}: cleared(M.fast(ray,o),t,a,b)
    case C.Bishop{}: cleared(M.fast(ray,o),t,a,b)
    case C.Rook{}: cleared(M.fast(ray,o),t,a,b)

def march(~X: Data, ~Y: Data, ~step: X -> P.Row -> Y -> Y, ~land: P.Land(X,Y), ctx: X, start: H.Cleared, wide: Bool, quick: Bool, t: F.Four, +w: Bool,
    +r: U32, ep: U32, +a: U32, +b: U32, dest: C.Cell, acc: Y) -> Y:
  match wide:
    case True{}: P.march(~X,~Y,~step,~land,ctx,start,True{},quick,F.as4(t),w,r,ep,0n,a,b,dest,acc)
    case False{}: P.try_step(~X,~Y,~step,~land,ctx,quick,start,w,r,0n,a,b,dest,acc)

def marched(~X: Data, ~Y: Data, ~step: X -> P.Row -> Y -> Y, ~land: P.Land(X,Y), +ctx: X, +start: H.Cleared, +wide: Bool, +quick: Bool, +t: F.Four, +w: Bool,
    +r: U32, +ep: U32, +a: U32, +b: U32, +dest: C.Cell, +acc: Y) ->
    {march(~X,~Y,~step,~land,ctx,start,wide,quick,t,w,r,ep,a,b,dest,acc) ==
      P.march(~X,~Y,~step,~land,ctx,start,wide,quick,F.as4(t),w,r,ep,0n,a,b,dest,acc) : Y}:
  match wide:
    case True{}: {==}
    case False{}: {==}

def send(~X: Data, ~Y: Data, ~step: X -> P.Row -> Y -> Y, ~land: P.Land(X,Y), ctx: X, start: H.Cleared, threat: Threats.Threat, ray: Maybe<&2,M.Mask>, o: M.Occupancy,
    on: Bool, t: F.Four, +w: Bool, +r: U32, ep: U32, +a: U32, +b: U32, +k: C.KindOfMan, dest: C.Cell, acc: Y) -> Y:
  match on k:
    case False{} _: acc
    case True{} C.King{}:
      march(~X,~Y,~step,~land,ctx,start,U32.is_eq(C.delta(C.file(a),C.file(b)),2),Threats.clear(threat,w,b),t,w,r,ep,a,b,dest,acc)
    case True{} _: P.direct(~X,~Y,~step,~land,ctx,start,path(t,k,a,b,ray,o),w,r,0n,a,b,k,dest,acc)

def direct_exact(~X: Data, ~Y: Data, ~step: X -> P.Row -> Y -> Y, ~land: P.Land(X,Y), +ctx: X, +start: H.Cleared, +t: F.Four, +w: Bool, +r: U32, +a: U32, +b: U32,
    +k: C.KindOfMan, +ray: Maybe<&2,M.Mask>, +o: M.Occupancy, +dest: C.Cell, +acc: Y) ->
    {P.direct(~X,~Y,~step,~land,ctx,start,path(t,k,a,b,ray,o),w,r,0n,a,b,k,dest,acc) ==
      P.direct(~X,~Y,~step,~land,ctx,start,P.path(F.as4(t),k,a,b,ray,o),w,r,0n,a,b,k,dest,acc) : Y}:
  Equal.cong(Bool,Y,v => P.direct(~X,~Y,~step,~land,ctx,start,v,w,r,0n,a,b,k,dest,acc),
    path(t,k,a,b,ray,o),P.path(F.as4(t),k,a,b,ray,o),path_exact(t,k,a,b,ray,o))

def sent(~X: Data, ~Y: Data, ~step: X -> P.Row -> Y -> Y, ~land: P.Land(X,Y), +ctx: X, +start: H.Cleared, +threat: Threats.Threat, +ray: Maybe<&2,M.Mask>, +o: M.Occupancy,
    +on: Bool, +t: F.Four, +w: Bool, +r: U32, +ep: U32, +a: U32, +b: U32, +k: C.KindOfMan, +dest: C.Cell, +acc: Y) ->
    {send(~X,~Y,~step,~land,ctx,start,threat,ray,o,on,t,w,r,ep,a,b,k,dest,acc) ==
      P.send(~X,~Y,~step,~land,ctx,start,True{},threat,ray,o,on,F.as4(t),w,r,ep,0n,a,b,k,dest,acc) : Y}:
  match on k:
    case False{} _: {==}
    case True{} C.King{}:
      marched(~X,~Y,~step,~land,ctx,start,U32.is_eq(C.delta(C.file(a),C.file(b)),2),Threats.clear(threat,w,b),t,w,r,ep,a,b,dest,acc)
    case True{} C.Pawn{}: direct_exact(~X,~Y,~step,~land,ctx,start,t,w,r,a,b,C.Pawn{},ray,o,dest,acc)
    case True{} C.Knight{}: direct_exact(~X,~Y,~step,~land,ctx,start,t,w,r,a,b,C.Knight{},ray,o,dest,acc)
    case True{} C.Queen{}: direct_exact(~X,~Y,~step,~land,ctx,start,t,w,r,a,b,C.Queen{},ray,o,dest,acc)
    case True{} C.Bishop{}: direct_exact(~X,~Y,~step,~land,ctx,start,t,w,r,a,b,C.Bishop{},ray,o,dest,acc)
    case True{} C.Rook{}: direct_exact(~X,~Y,~step,~land,ctx,start,t,w,r,a,b,C.Rook{},ray,o,dest,acc)

# Check pawns and pinned pieces in the same four slots. Promotions
# share a single legality test across all four promotion choices.
def offer(~X: Data, ~Y: Data, ~step: X -> P.Row -> Y -> Y, ctx: X, start: H.Cleared, on: Bool, t: F.Four, +w: Bool,
    +r: U32, ep: U32, +a: U32, +b: U32, +k: C.KindOfMan, d: C.Cell, acc: Y) -> Y:
  match on k:
    case False{} _: acc
    case True{} C.Pawn{}:
      P.endings(~X,~Y,~step,ctx,start,U32.is_eq(C.rank(b),C.choose(w,7,0)),Trial.pawn_step(t,w,ep,a,b),w,r,0n,a,b,d,acc)
    case True{} _: P.emit(~X,~Y,~step,ctx,start,Trial.geometry(t,r,w,ep,a,b,0,k),w,r,0n,a,b,0,k,d,acc)

def pushed(~X: Data, ~Y: Data, ~step: X -> P.Row -> Y -> Y, +ctx: X, +start: H.Cleared, +t: F.Four, +w: Bool,
    +r: U32, +ep: U32, +a: U32, +b: U32, +k: C.KindOfMan, +d: C.Cell, +acc: Y) ->
    {P.emit(~X,~Y,~step,ctx,start,Trial.geometry(t,r,w,ep,a,b,0,k),w,r,0n,a,b,0,k,d,acc) ==
      P.push(~X,~Y,~step,ctx,start,F.as4(t),w,r,ep,0n,a,b,k,0,d,acc) : Y}:
  %Trial.geometry_exact(t,r,w,ep,a,b,0,k) :
    {P.emit(~X,~Y,~step,ctx,start,Trial.geometry(t,r,w,ep,a,b,0,k),w,r,0n,a,b,0,k,d,acc) ==
      P.emit(~X,~Y,~step,ctx,start,_,w,r,0n,a,b,0,k,d,acc) : Y}
  {==}

def offered(~X: Data, ~Y: Data, ~step: X -> P.Row -> Y -> Y, +ctx: X, +start: H.Cleared, +on: Bool, +t: F.Four, +w: Bool,
    +r: U32, +ep: U32, +a: U32, +b: U32, +k: C.KindOfMan, +d: C.Cell, +acc: Y) ->
    {offer(~X,~Y,~step,ctx,start,on,t,w,r,ep,a,b,k,d,acc) ==
      P.offer(~X,~Y,~step,ctx,start,on,F.as4(t),w,r,ep,0n,a,b,k,d,acc) : Y}:
  match on k:
    case False{} _: {==}
    case True{} C.Pawn{}:
      +last = U32.is_eq(C.rank(b),C.choose(w,7,0))
      %Trial.pawn_exact(t,w,ep,a,b) :
        {P.endings(~X,~Y,~step,ctx,start,last,Trial.pawn_step(t,w,ep,a,b),w,r,0n,a,b,d,acc) ==
          P.endings(~X,~Y,~step,ctx,start,last,_,w,r,0n,a,b,d,acc) : Y}
      {==}
    case True{} C.Knight{}: pushed(~X,~Y,~step,ctx,start,t,w,r,ep,a,b,C.Knight{},d,acc)
    case True{} C.Bishop{}: pushed(~X,~Y,~step,ctx,start,t,w,r,ep,a,b,C.Bishop{},d,acc)
    case True{} C.Rook{}: pushed(~X,~Y,~step,ctx,start,t,w,r,ep,a,b,C.Rook{},d,acc)
    case True{} C.Queen{}: pushed(~X,~Y,~step,ctx,start,t,w,r,ep,a,b,C.Queen{},d,acc)
    case True{} C.King{}: pushed(~X,~Y,~step,ctx,start,t,w,r,ep,a,b,C.King{},d,acc)

def test(~X: Data, ~Y: Data, ~step: X -> P.Row -> Y -> Y, ~land: P.Land(X,Y), ctx: X, start: H.Cleared, free: Bool, threat: Threats.Threat, ray: Maybe<&2,M.Mask>, o: M.Occupancy,
    on: Bool, t: F.Four, w: Bool, r: U32, ep: U32, a: U32, b: U32, k: C.KindOfMan, d: C.Cell, acc: Y) -> Y:
  match free:
    case True{}: send(~X,~Y,~step,~land,ctx,start,threat,ray,o,on,t,w,r,ep,a,b,k,d,acc)
    case False{}: offer(~X,~Y,~step,ctx,start,on,t,w,r,ep,a,b,k,d,acc)

def tested(~X: Data, ~Y: Data, ~step: X -> P.Row -> Y -> Y, ~land: P.Land(X,Y), +ctx: X, +start: H.Cleared, +free: Bool, +threat: Threats.Threat, +ray: Maybe<&2,M.Mask>, +o: M.Occupancy,
    +on: Bool, +t: F.Four, +w: Bool, +r: U32, +ep: U32, +a: U32, +b: U32, +k: C.KindOfMan, +d: C.Cell, +acc: Y) ->
    {test(~X,~Y,~step,~land,ctx,start,free,threat,ray,o,on,t,w,r,ep,a,b,k,d,acc) ==
      P.send(~X,~Y,~step,~land,ctx,start,free,threat,ray,o,on,F.as4(t),w,r,ep,0n,a,b,k,d,acc) : Y}:
  match free:
    case True{}: sent(~X,~Y,~step,~land,ctx,start,threat,ray,o,on,t,w,r,ep,a,b,k,d,acc)
    case False{}: offered(~X,~Y,~step,ctx,start,on,t,w,r,ep,a,b,k,d,acc)

def walk(~X: Data, ~Y: Data, ~step: X -> P.Row -> Y -> Y, ~land: P.Land(X,Y), ~free: Bool, ~kind: C.KindOfMan -> C.KindOfMan, +ctx: X, +slots: F.Three, +threat: Threats.Threat, +o: M.Occupancy, bs: T.Squares,
    +t: F.Four, +w: Bool, +r: U32, +ep: U32, +a: U32, +color: Bool, +k: C.KindOfMan, acc: Y) -> Y:
  match bs:
    case T.End{}: acc
    case T.Aim{+b,+mask,ray,rest}:
      +dest = Parent.read(EmptyTarget.masked(mask,b,o),t,b)
      on = (U32.is_lt(a,64) && U32.is_lt(b,64)) && (Bool.not(Bool.xor(w,color)) && C.target_ok(w,dest))
      next = test(~X,~Y,~step,~land,ctx,H.Slots{slots},free,threat,ray,o,on,t,w,r,ep,a,b,kind(k),dest,acc)
      walk(~X,~Y,~step,~land,~free,~kind,ctx,slots,threat,o,rest,t,w,r,ep,a,color,k,next)

def walked(~X: Data, ~Y: Data, ~step: X -> P.Row -> Y -> Y, ~land: P.Land(X,Y), ~free: Bool, ~kind: C.KindOfMan -> C.KindOfMan, +ctx: X, +slots: F.Three, +threat: Threats.Threat, +o: M.Occupancy, +bs: T.Squares,
    +t: F.Four, +w: Bool, +r: U32, +ep: U32, +a: U32, +color: Bool, +k: C.KindOfMan, +acc: Y) ->
    {walk(~X,~Y,~step,~land,~free,~kind,ctx,slots,threat,o,bs,t,w,r,ep,a,color,k,acc) ==
      P.walk(~X,~Y,~step,~land,ctx,H.Slots{slots},free,threat,o,bs,F.as4(t),w,r,ep,0n,a,color,kind(k),acc) : Y}:
  match bs:
    case T.End{}: {==}
    case T.Aim{+b,+mask,+ray,+rest}:
      +dest = Parent.read(EmptyTarget.masked(mask,b,o),t,b)
      +on = (U32.is_lt(a,64) && U32.is_lt(b,64)) && (Bool.not(Bool.xor(w,color)) && C.target_ok(w,dest))
      +next = test(~X,~Y,~step,~land,ctx,H.Slots{slots},free,threat,ray,o,on,t,w,r,ep,a,b,kind(k),dest,acc)
      %Parent.read_exact(EmptyTarget.masked(mask,b,o),t,b) :
        {walk(~X,~Y,~step,~land,~free,~kind,ctx,slots,threat,o,rest,t,w,r,ep,a,color,k,next) ==
          P.walk(~X,~Y,~step,~land,ctx,H.Slots{slots},free,threat,o,rest,F.as4(t),w,r,ep,0n,a,color,kind(k),
            P.send(~X,~Y,~step,~land,ctx,H.Slots{slots},free,threat,ray,o,(U32.is_lt(a,64) && U32.is_lt(b,64)) &&
              (Bool.not(Bool.xor(w,color)) && C.target_ok(w,_)),F.as4(t),w,r,ep,0n,a,b,kind(k),_,acc)) : Y}
      %tested(~X,~Y,~step,~land,ctx,H.Slots{slots},free,threat,ray,o,on,t,w,r,ep,a,b,kind(k),dest,acc) :
        {walk(~X,~Y,~step,~land,~free,~kind,ctx,slots,threat,o,rest,t,w,r,ep,a,color,k,next) ==
          P.walk(~X,~Y,~step,~land,ctx,H.Slots{slots},free,threat,o,rest,F.as4(t),w,r,ep,0n,a,color,kind(k),_) : Y}
      walked(~X,~Y,~step,~land,~free,~kind,ctx,slots,threat,o,rest,t,w,r,ep,a,color,k,next)

def visits(~X: Data, ~Y: Data, ~step: X -> P.Row -> Y -> Y, ~land: P.Land(X,Y), ctx: X, +start: H.Cleared, free: Bool, o: M.Occupancy, bs: T.Squares,
    t: F.Four, +w: Bool, r: U32, ep: U32, a: U32, color: Bool, +k: C.KindOfMan, acc: Y) -> Y:
  match start free k:
    case H.Full{_} _ _: P.walk(~X,~Y,~step,~land,ctx,start,free,Threats.prepare(start,w,k),o,bs,F.as4(t),w,r,ep,0n,a,color,k,acc)
    case H.Slots{+slots} True{} C.King{}: walk(~X,~Y,~step,~land,~True{},~(u => C.King{}),ctx,slots,Threats.prepare(start,w,k),o,bs,t,w,r,ep,a,color,k,acc)
    case H.Slots{+slots} True{} _: walk(~X,~Y,~step,~land,~True{},~(u => u),ctx,slots,Threats.prepare(start,w,k),o,bs,t,w,r,ep,a,color,k,acc)
    case H.Slots{+slots} False{} C.Pawn{}: walk(~X,~Y,~step,~land,~False{},~(u => C.Pawn{}),ctx,slots,Threats.prepare(start,w,k),o,bs,t,w,r,ep,a,color,k,acc)
    case H.Slots{+slots} False{} _: walk(~X,~Y,~step,~land,~False{},~(u => u),ctx,slots,Threats.prepare(start,w,k),o,bs,t,w,r,ep,a,color,k,acc)

def visits_exact(~X: Data, ~Y: Data, ~step: X -> P.Row -> Y -> Y, ~land: P.Land(X,Y), +ctx: X, +start: H.Cleared, +free: Bool, +o: M.Occupancy, +bs: T.Squares,
    +t: F.Four, +w: Bool, +r: U32, +ep: U32, +a: U32, +color: Bool, +k: C.KindOfMan, +acc: Y) ->
    {visits(~X,~Y,~step,~land,ctx,start,free,o,bs,t,w,r,ep,a,color,k,acc) ==
      P.walk(~X,~Y,~step,~land,ctx,start,free,Threats.prepare(start,w,k),o,bs,F.as4(t),w,r,ep,0n,a,color,k,acc) : Y}:
  match start free k:
    case H.Full{_} _ _: {==}
    case H.Slots{+slots} True{} C.King{}: walked(~X,~Y,~step,~land,~True{},~(u => C.King{}),ctx,slots,Threats.prepare(start,w,k),o,bs,t,w,r,ep,a,color,k,acc)
    case H.Slots{+slots} True{} C.Pawn{}: walked(~X,~Y,~step,~land,~True{},~(u => u),ctx,slots,Threats.prepare(start,w,k),o,bs,t,w,r,ep,a,color,k,acc)
    case H.Slots{+slots} True{} C.Knight{}: walked(~X,~Y,~step,~land,~True{},~(u => u),ctx,slots,Threats.prepare(start,w,k),o,bs,t,w,r,ep,a,color,k,acc)
    case H.Slots{+slots} True{} C.Bishop{}: walked(~X,~Y,~step,~land,~True{},~(u => u),ctx,slots,Threats.prepare(start,w,k),o,bs,t,w,r,ep,a,color,k,acc)
    case H.Slots{+slots} True{} C.Rook{}: walked(~X,~Y,~step,~land,~True{},~(u => u),ctx,slots,Threats.prepare(start,w,k),o,bs,t,w,r,ep,a,color,k,acc)
    case H.Slots{+slots} True{} C.Queen{}: walked(~X,~Y,~step,~land,~True{},~(u => u),ctx,slots,Threats.prepare(start,w,k),o,bs,t,w,r,ep,a,color,k,acc)
    case H.Slots{+slots} False{} C.Pawn{}: walked(~X,~Y,~step,~land,~False{},~(u => C.Pawn{}),ctx,slots,Threats.prepare(start,w,k),o,bs,t,w,r,ep,a,color,k,acc)
    case H.Slots{+slots} False{} C.King{}: walked(~X,~Y,~step,~land,~False{},~(u => u),ctx,slots,Threats.prepare(start,w,k),o,bs,t,w,r,ep,a,color,k,acc)
    case H.Slots{+slots} False{} C.Knight{}: walked(~X,~Y,~step,~land,~False{},~(u => u),ctx,slots,Threats.prepare(start,w,k),o,bs,t,w,r,ep,a,color,k,acc)
    case H.Slots{+slots} False{} C.Bishop{}: walked(~X,~Y,~step,~land,~False{},~(u => u),ctx,slots,Threats.prepare(start,w,k),o,bs,t,w,r,ep,a,color,k,acc)
    case H.Slots{+slots} False{} C.Rook{}: walked(~X,~Y,~step,~land,~False{},~(u => u),ctx,slots,Threats.prepare(start,w,k),o,bs,t,w,r,ep,a,color,k,acc)
    case H.Slots{+slots} False{} C.Queen{}: walked(~X,~Y,~step,~land,~False{},~(u => u),ctx,slots,Threats.prepare(start,w,k),o,bs,t,w,r,ep,a,color,k,acc)

type Input<-X: Data> is Data:
  Source{ctx: X, occupied: M.Occupancy, board: F.Four, w: Bool, r: U32, ep: U32, a: U32, color: Bool, k: C.KindOfMan}

def apply(~X: Data, ~Y: Data, ~step: X -> P.Row -> Y -> Y, ~land: P.Land(X,Y), x: Input<X>, bs: T.Squares, acc: Y) -> Y:
  match x:
    case Source{ctx,o,+t,+w,r,ep,+a,color,+k}:
      +start = Parent.lift(t,a)
      visits(~X,~Y,~step,~land,ctx,start,Pin.free(start,w,k),o,bs,t,w,r,ep,a,color,k,acc)

def applied(~X: Data, ~Y: Data, ~step: X -> P.Row -> Y -> Y, ~land: P.Land(X,Y), +ctx: X, +o: M.Occupancy, +bs: T.Squares,
    +t: F.Four, +w: Bool, +r: U32, +ep: U32, +a: U32, +color: Bool, +k: C.KindOfMan, +acc: Y) ->
    {apply(~X,~Y,~step,~land,Source{ctx,o,t,w,r,ep,a,color,k},bs,acc) ==
      P.visit(~X,~Y,~step,~land,ctx,o,bs,F.as4(t),w,r,ep,0n,a,color,k,acc) : Y}:
  +start = Parent.lift(t,a)
  %Parent.lifted(t,a) :
    {visits(~X,~Y,~step,~land,ctx,start,Pin.free(start,w,k),o,bs,t,w,r,ep,a,color,k,acc) ==
      P.walk(~X,~Y,~step,~land,ctx,_,Pin.free(_,w,k),Threats.prepare(_,w,k),o,bs,F.as4(t),w,r,ep,0n,a,color,k,acc) : Y}
  visits_exact(~X,~Y,~step,~land,ctx,start,Pin.free(start,w,k),o,bs,t,w,r,ep,a,color,k,acc)


def scan(~X: Data, ~Y: Data, ~step: X -> P.Row -> Y -> Y, ~land: P.Land(X,Y), ctx: X, o: M.Occupancy, book: T.Table, on: Bool, t: F.Four, +w: Bool,
    +r: U32, ep: U32, +a: U32, color: Bool, +k: C.KindOfMan, acc: Y) -> Y:
  match on:
    case False{}: acc
    case True{}:
      T.seek(~Input<X>,~Y,~(x => bs => v => apply(~X,~Y,~step,~land,x,bs,v)),Source{ctx,o,t,w,r,ep,a,color,k},
        book,64n,T.rule(w,r,k),a,a,T.lane(a),acc)

def scanned(~X: Data, ~Y: Data, ~step: X -> P.Row -> Y -> Y, ~land: P.Land(X,Y), +ctx: X, +o: M.Occupancy, +book: T.Table, +on: Bool, +t: F.Four, +w: Bool,
    +r: U32, +ep: U32, +a: U32, +color: Bool, +k: C.KindOfMan, +acc: Y) ->
    {scan(~X,~Y,~step,~land,ctx,o,book,on,t,w,r,ep,a,color,k,acc) ==
      P.scan_from(~X,~Y,~step,~land,ctx,o,book,64n,on,F.as4(t),w,r,ep,0n,a,color,k,acc) : Y}:
  match on:
    case False{}: {==}
    case True{}:
      +rule = T.rule(w,r,k)
      +bs = T.chosen_squares(book,64n,rule,a,a,T.lane(a))
      +x = {Source{ctx,o,t,w,r,ep,a,color,k} : Input<X>}
      +y = {P.Source{ctx,o,F.as4(t),w,r,ep,0n,a,color,k} : P.Input<X>}
      +v = P.scan_from(~X,~Y,~step,~land,ctx,o,book,64n,on,F.as4(t),w,r,ep,0n,a,color,k,acc)
      Equal.trans(Y,scan(~X,~Y,~step,~land,ctx,o,book,on,t,w,r,ep,a,color,k,acc),apply(~X,~Y,~step,~land,x,bs,acc),v,
        T.choice(~Input<X>,~Y,~(q => ls => z => apply(~X,~Y,~step,~land,q,ls,z)),x,book,64n,rule,a,a,T.lane(a),acc),
        Equal.trans(Y,apply(~X,~Y,~step,~land,x,bs,acc),P.apply(~X,~Y,~step,~land,y,bs,acc),v,
          applied(~X,~Y,~step,~land,ctx,o,bs,t,w,r,ep,a,color,k,acc),
          Equal.sym(Y,v,P.apply(~X,~Y,~step,~land,y,bs,acc),T.choice(~P.Input<X>,~Y,
            ~(q => ls => z => P.apply(~X,~Y,~step,~land,q,ls,z)),y,book,64n,rule,a,a,T.lane(a),acc))))

type Context<-X: Data> is Data:
  Job{ctx: X, occupied: M.Occupancy, book: T.Table, board: F.Four, w: Bool, r: U32, ep: U32}

def act(~X: Data, ~Y: Data, ~step: X -> P.Row -> Y -> Y, ~land: P.Land(X,Y), x: Context<X>, a: U32, +color: Bool, k: C.KindOfMan, acc: Y) -> Y:
  match x:
    case Job{ctx,o,book,t,+w,r,ep}:
      scan(~X,~Y,~step,~land,ctx,o,book,Bool.not(Bool.xor(w,color)),t,w,r,ep,a,color,k,acc)

def swept(~X: Data, ~Y: Data, ~step: X -> P.Row -> Y -> Y, ~land: P.Land(X,Y), +ctx: X, +o: M.Occupancy, +book: T.Table, +cells: B.Board, +n: Nat, +a: U32,
    +t: F.Four, +w: Bool, +r: U32, +ep: U32, +acc: Y) ->
    {Board.walk(~Context<X>,~Y,~(x => s => u => l => z => act(~X,~Y,~step,~land,x,s,u,l,z)),Job{ctx,o,book,t,w,r,ep},cells,n,a,acc) ==
      P.sweep(~X,~Y,~step,~land,ctx,o,book,cells,n,a,F.as4(t),w,r,ep,0n,acc) : Y}:
  match cells n:
    case B.End{_} _: {==}
    case B.Occupied{_,_,_,_} 0n: {==}
    case B.Occupied{_,+color,+k,+rest} 1n++j:
      +d = B.gap(rest)
      +m = Nat.sub(j,d)
      +b = Sites.offset(Nat.min(j,d),U32.inc(a))
      +on = Bool.not(Bool.xor(w,color))
      +next = scan(~X,~Y,~step,~land,ctx,o,book,on,t,w,r,ep,a,color,k,acc)
      %scanned(~X,~Y,~step,~land,ctx,o,book,on,t,w,r,ep,a,color,k,acc) :
        {Board.walk(~Context<X>,~Y,~(x => s => u => l => z => act(~X,~Y,~step,~land,x,s,u,l,z)),Job{ctx,o,book,t,w,r,ep},rest,m,b,next) ==
          P.sweep(~X,~Y,~step,~land,ctx,o,book,rest,m,b,F.as4(t),w,r,ep,0n,_) : Y}
      swept(~X,~Y,~step,~land,ctx,o,book,rest,m,b,t,w,r,ep,next)

def load(~X: Data, ~Y: Data, ~step: X -> P.Row -> Y -> Y, ~land: P.Land(X,Y), ctx: X, book: T.Table, q: F.Target, acc: Y) -> Y:
  match q:
    case F.Target{+t,w,r,ep}:
      Safety.run(~Context<X>,~Y,~(x => s => u => l => z => act(~X,~Y,~step,~land,x,s,u,l,z)),
        Job{ctx,Parent.occupied(t),book,t,w,r,ep},t,acc)

def loaded(~X: Data, ~Y: Data, ~step: X -> P.Row -> Y -> Y, ~land: P.Land(X,Y), +ctx: X, +book: T.Table, +q: F.Target, +acc: Y) ->
    {load(~X,~Y,~step,~land,ctx,book,q,acc) == P.load(~X,~Y,~step,~land,ctx,book,P.sparse(q),acc) : Y}:
  match q:
    case F.Target{+t,+w,+r,+ep}:
      +b = F.as4(t)
      +d = B.gap(b)
      +n = Nat.sub(64n,d)
      +a = Sites.offset(Nat.min(64n,d),0)
      +o = Parent.occupied(t)
      +job = {Job{ctx,o,book,t,w,r,ep} : Context<X>}
      %Parent.occupancy(t) :
        {load(~X,~Y,~step,~land,ctx,book,q,acc) == P.sweep(~X,~Y,~step,~land,ctx,_,book,b,n,a,b,w,r,ep,0n,acc) : Y}
      Equal.trans(Y,load(~X,~Y,~step,~land,ctx,book,q,acc),
        Board.run(~Context<X>,~Y,~(x => s => u => l => z => act(~X,~Y,~step,~land,x,s,u,l,z)),job,b,acc),
        P.sweep(~X,~Y,~step,~land,ctx,o,book,b,n,a,b,w,r,ep,0n,acc),
        Safety.ran(~Context<X>,~Y,~(x => s => u => l => z => act(~X,~Y,~step,~land,x,s,u,l,z)),job,t,acc),
        swept(~X,~Y,~step,~land,ctx,o,book,b,n,a,t,w,r,ep,acc))
