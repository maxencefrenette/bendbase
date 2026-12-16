import Base
import ./fixed_move.bend as H
import ./quiet_weight.bend as Weight
import ./pawn_graph.bend as Graph
import ../laws/move_rules.bend as C
import ./quiet_move.bend as Q
import ./quiet_board.bend as Shift
import ./quiet_target.bend as Target
import ./quiet_links.bend as Links
import ./sparse_board.bend as B
import ./sparse_moves.bend as P
import ./pending_edges.bend as J
import ./move_targets.bend as Targets
import ./table_address.bend as A
import ./table_layout.bend as Plane
import ./small_address.bend as Short
import ./four_man_index.bend as I
import ./four_man_graph.bend as D
import ./four_man_material.bend as M
import ./pawn_index.bend as Pawns
import ./pawn_value.bend as V
import ./pawn_sparse.bend as E
import ./pawn_sparse_index.bend as Z
import ./three_man_index.bend as Three
import ./fixed_board.bend as F
import ./king_safety.bend as K

# A quiet move stays on the same pawn plane. The fixed pawns therefore
# have to retain their squares, including on en passant planes.
type Source is Data:
  Source{width: Nat, castle: Bool, layout: Pawns.Layout, raw: U32, path: Graph.Route}

def base(x: Source) -> E.Slice:
  match x:
    case Source{w, c, s, _, path}: E.Slice{w, c, s, path}

def cells(s: Pawns.Layout, +raw: U32) -> C.Board: Pawns.extras(s, Pawns.kings(raw), raw)

def board(x: Source) -> C.Board:
  match x:
    case Source{_, _, s, raw, _}: cells(s, raw)

def index(c: Bool, s: Pawns.Layout, k: A.Key) -> U32: A.low(Plane.board_key(Z.layout(c, s), k))

def source(w: Nat, +c: Bool, +s: Pawns.Layout, +k: A.Key) -> Source:
  Source{w, c, s, index(c, s, k), Graph.plan(Z.layout(c,s),k)}

def shifted(s: Pawns.Layout, +a: U32, +b: U32, +old: U32, +raw: U32) -> Bool:
  match s:
    case Pawns.Solo{_, +i}: Shift.kings(a, b, old, raw) && Shift.agrees(a, b, i, i)
    case Pawns.WithPiece{_, +i, _, _}: Shift.fits(a, b, old, raw, i, I.square(old, 13n), i, I.square(raw, 13n))
    case Pawns.WithPawn{_, +i, _, +j}: Shift.fits(a, b, old, raw, i, j, i, j)

def fields(+c: Bool, +s: Pawns.Layout, old: U32, +a: U32, +b: U32, z: U32, p: Target.Header, +l: A.Key) -> Bool:
  +raw = index(c, s, l)
  (Shift.allowed(a, b, z) && shifted(s, a, b, old, raw)) &&
    (Z.candidate(c, s, l) && (Weight.placed(s,raw) && Target.agrees(Three.bit(raw, 1), Plane.rights(Z.layout(c, s), l), p)))

def confirmed(+c: Bool, +s: Pawns.Layout, old: U32, +a: U32, +b: U32, z: U32, p: P.Child, +l: A.Key) -> Bool:
  fields(c,s,old,a,b,z,Target.header(p),l)

def accept(c: Bool, s: Pawns.Layout, p: P.Child, k: A.Key, l: A.Key, t: J.Pending, on: Bool) -> J.Pending:
  match on:
    case True{}: D.link(~J.Reset, ~P.Position, k, t)
    case False{}: E.indexed(c, s, p, k, l, t)

def step(x: Source, row: P.Row, t: J.Pending) -> J.Pending:
  match x row:
    case Source{w, +c, +s, old, path} P.Played{C.Step{+a, +b, +z}, +p, False{}}:
      +k = E.route(path,c,s,C.Step{a,b,z},p)
      +l = Short.clip(w, k)
      accept(c, s, p, k, l, t, confirmed(c, s, old, a, b, z, p, l))
    case Source{w, c, s, _, path} P.Played{_, _, True{}}: E.edge(w, c, s, path, row, t)

# In the common orientation the pawn stays on its square
# during a quiet move. Give the address check its layout before decoding the key.
def inspect(c: Bool, s: Pawns.Layout, old: U32, a: U32, b: U32, p: Target.Header, l: A.Key) -> Bool:
  match c s:
    case False{} Pawns.WithPiece{True{},i,v,x}:
      fields(False{},Pawns.WithPiece{True{},i,v,x},old,a,b,0,p,l)
    case True{} Pawns.WithPiece{True{},i,v,M.Rook{}}:
      fields(True{},Pawns.WithPiece{True{},i,v,M.Rook{}},old,a,b,0,p,l)
    case _ _: fields(c,s,old,a,b,0,p,l)

def inspected(+c: Bool, +s: Pawns.Layout, +old: U32, +a: U32, +b: U32, +p: Target.Header, +l: A.Key) ->
    {fields(c,s,old,a,b,0,p,l) == inspect(c,s,old,a,b,p,l) : Bool}:
  match c s:
    case False{} Pawns.WithPiece{True{},_,_,_}: {==}
    case False{} Pawns.WithPiece{False{},_,_,_}: {==}
    case True{} Pawns.WithPiece{True{},_,_,M.Rook{}}: {==}
    case True{} Pawns.WithPiece{True{},_,_,M.Queen{}}: {==}
    case True{} Pawns.WithPiece{True{},_,_,M.Bishop{}}: {==}
    case True{} Pawns.WithPiece{True{},_,_,M.Knight{}}: {==}
    case True{} Pawns.WithPiece{False{},_,_,_}: {==}
    case False{} Pawns.Solo{_,_}: {==}
    case True{} Pawns.Solo{_,_}: {==}
    case False{} Pawns.WithPawn{_,_,_,_}: {==}
    case True{} Pawns.WithPawn{_,_,_,_}: {==}

# A verified quiet step can be recorded without building a board.
# Reuse the general checker for unconfirmed destinations and captures.
def direct(ok: Bool, k: A.Key, x: Source, start: H.Cleared, w: Bool, r: U32, h: Nat, a: U32, b: U32, kind: C.KindOfMan, t: J.Pending) -> J.Pending:
  match ok:
    case True{}: D.link(~J.Reset,~P.Position,k,t)
    case False{}: step(x,P.landing(start,w,r,h,a,b,kind,C.Vacant{}),t)

def place(x: Source, start: H.Cleared, +w: Bool, +r: U32, h: Nat, +a: U32, +b: U32, kind: C.KindOfMan, d: C.Cell, t: J.Pending) -> J.Pending:
  match x d:
    case Source{+n,+c,+s,+old,Graph.Local{+i}} C.Vacant{}:
      +k = Graph.hint(i,C.Step{a,b,0})
      +l = Short.clip(n,k)
      yes = inspect(c,s,old,a,b,Target.Flags{Bool.not(w),r,64},l)
      direct(yes,k,Source{n,c,s,old,Graph.Local{i}},start,w,r,h,a,b,kind,t)
    case _ _: step(x,P.landing(start,w,r,h,a,b,kind,d),t)

def land(x: Source, start: H.Cleared, w: Bool, r: U32, h: Nat, a: U32, b: U32, k: C.KindOfMan, d: C.Cell, t: J.Pending) -> J.Pending:
  place(x,start,w,r,h,a,b,k,d,t)

def directed(+n: Nat, +c: Bool, +s: Pawns.Layout, +old: U32, +i: U32, +start: H.Cleared, +w: Bool, +r: U32, +h: Nat, +a: U32, +b: U32, +kind: C.KindOfMan, +t: J.Pending,
    +ok: Bool, eq: {fields(c,s,old,a,b,0,Target.Flags{Bool.not(w),r,64},Short.clip(n,Graph.hint(i,C.Step{a,b,0}))) == ok : Bool}) ->
    {direct(ok,Graph.hint(i,C.Step{a,b,0}),Source{n,c,s,old,Graph.Local{i}},start,w,r,h,a,b,kind,t) ==
      step(Source{n,c,s,old,Graph.Local{i}},P.landing(start,w,r,h,a,b,kind,C.Vacant{}),t) : J.Pending}:
  match ok:
    case False{}: {==}
    case True{}:
      +k = Graph.hint(i,C.Step{a,b,0})
      +l = Short.clip(n,k)
      +yes = fields(c,s,old,a,b,0,Target.Flags{Bool.not(w),r,64},l)
      +p = {P.Child{H.land(start,b,C.Man{w,kind}),Bool.not(w),r,64,C.next_clock(h,False{})} : P.Child}
      %Equal.sym(Bool,yes,True{},eq) : {D.link(~J.Reset,~P.Position,k,t) == accept(c,s,p,k,l,t,_) : J.Pending}
      {==}

def landed(+x: Source, +start: H.Cleared, +w: Bool, +r: U32, +h: Nat, +a: U32, +b: U32, +kind: C.KindOfMan, +d: C.Cell, +t: J.Pending) ->
    {land(x,start,w,r,h,a,b,kind,d,t) == step(x,P.landing(start,w,r,h,a,b,kind,d),t) : J.Pending}:
  match x d:
    case Source{+n,+c,+s,+old,Graph.Local{+i}} C.Vacant{}:
      +k = Graph.hint(i,C.Step{a,b,0})
      +l = Short.clip(n,k)
      +yes = inspect(c,s,old,a,b,Target.Flags{Bool.not(w),r,64},l)
      directed(n,c,s,old,i,start,w,r,h,a,b,kind,t,yes,inspected(c,s,old,a,b,Target.Flags{Bool.not(w),r,64},l))
    case Source{_,_,_,_,Graph.Local{_}} C.Man{_,_}: {==}
    case Source{_,_,_,_,Graph.General{}} _: {==}

def load(w: Nat, c: Bool, s: Pawns.Layout, k: A.Key, book: Targets.Table, p: P.Position) -> J.Pending:
  P.load(~Source, ~J.Pending, ~step, ~land, source(w, c, s, k), book, p, D.End{})

def transfer(+s: Pawns.Layout, +old: U32, +raw: U32, +a: U32, +b: U32, +ok: {shifted(s, a, b, old, raw) == True{} : Bool}) ->
    Shift.Transport(cells(s, old), cells(s, raw), a, b):
  match s:
    case Pawns.Solo{+w, +i}:
      +ks = Shift.kings(a, b, old, raw)
      +same = Shift.agrees(a, b, i, i)
      Shift.lift(Pawns.kings(old), Pawns.kings(raw), i, i, w, C.Pawn{}, a, b, Shift.full(old),
        K.and_right(ks, same, ok), Shift.kings_exact(a, b, old, raw, K.and_left(ks, same, ok)))
    case Pawns.WithPiece{+w, +i, +v, +k}:
      Shift.slots_exact(a, b, old, raw, i, I.square(old, 13n), i, I.square(raw, 13n), w, C.Pawn{}, v, M.kind(k), ok)
    case Pawns.WithPawn{+w, +i, +v, +j}:
      Shift.slots_exact(a, b, old, raw, i, j, i, j, w, C.Pawn{}, v, C.Pawn{}, ok)

def moved(+s: Pawns.Layout, +old: U32, +raw: U32, +a: U32, +b: U32, +z: U32, +p: P.Child,
    rule: Q.Effect(cells(s, old), a, b, Target.dense(p), U32.is_eq(z, 0), False{}, Q.two(a, b)),
    +ok: {Shift.allowed(a, b, z) && shifted(s, a, b, old, raw) == True{} : Bool}) ->
    {Target.dense(p) == B.expand(F.as4(Z.board(s, raw))) : C.Board}:
  +plain = Shift.allowed(a, b, z)
  +fits = shifted(s, a, b, old, raw)
  %Equal.sym(C.Board, B.expand(F.as4(Z.board(s, raw))), cells(s, raw), Z.board_exact(s, raw)) :
    {Target.dense(p) == _ : C.Board}
  Shift.child(cells(s, old), cells(s, raw), a, b, z, Target.dense(p), rule, K.and_left(plain, fits, ok),
    transfer(s, old, raw, a, b, K.and_right(plain, fits, ok)))

def accepted(+c: Bool, +s: Pawns.Layout, +old: U32, +a: U32, +b: U32, +z: U32, +p: P.Child, +k: A.Key, +l: A.Key, +t: J.Pending,
    +on: Bool, rule: Q.Effect(cells(s, old), a, b, Target.dense(p), U32.is_eq(z, 0), False{}, Q.two(a, b)),
    +eq: {confirmed(c, s, old, a, b, z, p, l) == on : Bool}) ->
    {accept(c, s, p, k, l, t, on) == E.indexed(c, s, p, k, l, t) : J.Pending}:
  match on:
    case False{}: {==}
    case True{}:
      +raw = index(c, s, l)
      +rights = Plane.rights(Z.layout(c, s), l)
      +fits = Shift.allowed(a, b, z) && shifted(s, a, b, old, raw)
      +onboard = Z.candidate(c, s, l)
      +material = Weight.placed(s,raw)
      +fields = Target.agrees(Three.bit(raw, 1), rights, Target.header(p))
      +state = material && fields
      +valid = K.and_right(fits, onboard && state, eq)
      +tail = K.and_right(onboard,state,valid)
      Target.direct(~V.legacy, p, Z.board(s, raw), Three.bit(raw, 1), rights, onboard, k, t,
        moved(s, old, raw, a, b, z, p, rule, K.and_left(fits, onboard && state, eq)),
        K.and_left(onboard, state, valid),
        Target.enough(~V.legacy,cells(s,raw),Z.board(s,raw),Z.board_exact(s,raw),
          Weight.pawns(s,raw,K.and_left(material,fields,tail))),
        K.and_right(material,fields,tail))

def each(+x: Source, +row: P.Row, +t: J.Pending, rule: Q.Rule(board(x), P.result(row))) ->
    {step(x, row, t) == E.step(base(x), row, t) : J.Pending}:
  match x row:
    case Source{+w, +c, +s, +old, +path} P.Played{C.Step{+a, +b, +z}, +p, False{}}:
      +k = E.route(path,c,s,C.Step{a,b,z},p)
      +l = Short.clip(w, k)
      accepted(c, s, old, a, b, z, p, k, l, t, confirmed(c, s, old, a, b, z, p, l), rule, {==})
    case Source{_, _, _, _, _} P.Played{_, _, True{}}: {==}

def loaded(+w: Nat, +c: Bool, +s: Pawns.Layout, +k: A.Key, +ep: U32, +book: Targets.Table, valid: Targets.Good(64n, book)) ->
    {load(w, c, s, k, book, Z.position(c, s, k, ep)) == E.pending(w, c, s, Graph.plan(Z.layout(c,s),k), P.rows(Z.position(c, s, k, ep))) : J.Pending}:
  Links.loaded(~Source, ~E.Slice, ~step, ~land, ~landed, ~E.step, ~base, ~board, ~each,
    source(w, c, s, k), book, Z.position(c, s, k, ep), valid, Z.board_exact(s, index(c, s, k)))
