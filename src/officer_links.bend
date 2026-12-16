import Base
import ./kvk_move.bend as No
import ./fixed_move.bend as H
import ./quiet_weight.bend as Weight
import ../laws/move_rules.bend as C
import ./quiet_move.bend as Q
import ./quiet_board.bend as Shift
import ./quiet_target.bend as Target
import ./quiet_links.bend as Links
import ./sparse_board.bend as B
import ./sparse_moves.bend as P
import ./pending_edges.bend as J
import ./move_targets.bend as Targets
import ./material_weight.bend as W
import ./table_address.bend as A
import ./four_man_index.bend as I
import ./four_man_graph.bend as D
import ./four_man_sparse_edges.bend as E
import ./four_man_material.bend as M
import ./three_man_index.bend as Three
import ./fixed_board.bend as F
import ./king_safety.bend as K

# The parent index is already known. For a quiet move we can compare
# the four relocated squares directly, without decoding another board.
def cells(+pair: M.Pairing, +w: Bool, +raw: U32) -> C.Board:
  Shift.slots(raw, I.square(raw, 13n), I.square(raw, 19n), w, I.first_kind(pair), I.second_color(pair, w), I.second_kind(pair))

def board(x: E.Source) -> C.Board:
  match x:
    case E.Source{D.Layout{pair, w, _}, raw}: cells(pair, w, raw)

def source(+s: D.Layout, k: A.Key) -> E.Source:
  E.Source{s, D.raw(s, k)}

def shifted(+a: U32, +b: U32, +old: U32, +raw: U32) -> Bool:
  Shift.fits(a, b, old, raw, I.square(old, 13n), I.square(old, 19n), I.square(raw, 13n), I.square(raw, 19n))

def rights(raw: U32) -> U32: U32.and(U32.shrn(raw, 25n), 15)

def fields(+s: D.Layout, old: U32, +a: U32, +b: U32, z: U32, p: Target.Header, +l: A.Key) -> Bool:
  match s:
    case D.Layout{+pair,+u,n}:
      +raw = I.physical(n,pair,u,A.low(l))
      (Shift.allowed(a, b, z) && shifted(a, b, old, raw)) &&
        ((I.used(pair, raw) && I.possible(rights(raw),pair,u,raw)) && (Weight.separate(I.square(raw,13n),I.square(raw,19n)) && Target.agrees(Three.bit(raw, 1), rights(raw), p)))

def confirmed(+s: D.Layout, old: U32, +a: U32, +b: U32, z: U32, p: P.Child, +l: A.Key) -> Bool:
  fields(s,old,a,b,z,Target.header(p),l)

def accept(s: D.Layout, p: P.Child, k: A.Key, l: A.Key, t: J.Pending, on: Bool) -> J.Pending:
  match on:
    case True{}: D.link(~J.Reset, ~P.Position, k, t)
    case False{}: E.indexed(s, p, k, l, t)

def send(fast: Bool, +s: D.Layout, +old: U32, +a: U32, +b: U32, +z: U32, +p: P.Child, t: J.Pending) -> J.Pending:
  +k = E.route(fast,s,old,C.Step{a,b,z},p)
  +l = D.slot_address(s,k)
  accept(s,p,k,l,t,confirmed(s,old,a,b,z,p,l))

def step(x: E.Source, row: P.Row, t: J.Pending) -> J.Pending:
  match x row:
    case E.Source{+s,+old} P.Played{C.Step{a,b,z},p,False{}}: send(D.plain(s,old),s,old,a,b,z,p,t)
    case E.Source{_,_} P.Played{_,_,True{}}: E.step(x,row,t)

# A normal quiet move needs only an index. On any other path, fall
# back to the general move checker with a fully materialized child.
def direct(ok: Bool, l: A.Key, x: E.Source, start: H.Cleared, w: Bool, r: U32, h: Nat, a: U32, b: U32, k: C.KindOfMan, d: C.Cell, t: J.Pending) -> J.Pending:
  match ok:
    case True{}: D.link(~J.Reset,~P.Position,l,t)
    case False{}: step(x,P.landing(start,w,r,h,a,b,k,d),t)

def place(x: E.Source, start: H.Cleared, +w: Bool, +r: U32, h: Nat, +a: U32, +b: U32, k: C.KindOfMan, +d: C.Cell, t: J.Pending) -> J.Pending:
  match x:
    case E.Source{+s,+old}:
      +key = D.hint(s,old,C.Step{a,b,0})
      ok = (C.vacant(d) && D.plain(s,old)) && fields(s,old,a,b,0,Target.Flags{Bool.not(w),r,64},D.slot_address(s,key))
      direct(ok,key,E.Source{s,old},start,w,r,h,a,b,k,d,t)

def land(x: E.Source, start: H.Cleared, w: Bool, r: U32, h: Nat, a: U32, b: U32, k: C.KindOfMan, d: C.Cell, t: J.Pending) -> J.Pending:
  place(x,start,w,r,h,a,b,k,d,t)

def child(start: H.Cleared, +w: Bool, r: U32, h: Nat, b: U32, k: C.KindOfMan) -> P.Child:
  P.Child{H.land(start,b,C.Man{w,k}),Bool.not(w),r,64,C.next_clock(h,False{})}

def directed(+s: D.Layout, +old: U32, +start: H.Cleared, +w: Bool, +r: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +d: C.Cell, +t: J.Pending,
    +ok: Bool, +eq: {(C.vacant(d) && D.plain(s,old)) && fields(s,old,a,b,0,Target.Flags{Bool.not(w),r,64},D.slot_address(s,D.hint(s,old,C.Step{a,b,0}))) == ok : Bool}) ->
    {direct(ok,D.hint(s,old,C.Step{a,b,0}),E.Source{s,old},start,w,r,h,a,b,k,d,t) ==
      step(E.Source{s,old},P.landing(start,w,r,h,a,b,k,d),t) : J.Pending}:
  match d ok:
    case _ False{}: {==}
    case C.Man{_,_} True{}: Empty.absurd({D.link(~J.Reset,~P.Position,D.hint(s,old,C.Step{a,b,0}),t) ==
      step(E.Source{s,old},P.landing(start,w,r,h,a,b,k,d),t) : J.Pending},No.absurd_bool(eq))
    case C.Vacant{} True{}:
      +key = D.hint(s,old,C.Step{a,b,0})
      +l = D.slot_address(s,key)
      +good = fields(s,old,a,b,0,Target.Flags{Bool.not(w),r,64},l)
      +p = child(start,w,r,h,b,k)
      %Equal.sym(Bool,D.plain(s,old),True{},K.and_left(D.plain(s,old),good,eq)) : {D.link(~J.Reset,~P.Position,key,t) == send(_,s,old,a,b,0,p,t) : J.Pending}
      %Equal.sym(Bool,good,True{},K.and_right(D.plain(s,old),good,eq)) : {D.link(~J.Reset,~P.Position,key,t) == accept(s,p,key,l,t,_) : J.Pending}
      {==}

def landed(+x: E.Source, +start: H.Cleared, +w: Bool, +r: U32, +h: Nat, +a: U32, +b: U32, +k: C.KindOfMan, +d: C.Cell, +t: J.Pending) ->
    {land(x,start,w,r,h,a,b,k,d,t) == step(x,P.landing(start,w,r,h,a,b,k,d),t) : J.Pending}:
  match x:
    case E.Source{+s,+old}:
      +key = D.hint(s,old,C.Step{a,b,0})
      +ok = (C.vacant(d) && D.plain(s,old)) && fields(s,old,a,b,0,Target.Flags{Bool.not(w),r,64},D.slot_address(s,key))
      directed(s,old,start,w,r,h,a,b,k,d,t,ok,{==})

def load(+s: D.Layout, k: A.Key, book: Targets.Table, p: P.Position) -> J.Pending:
  P.load(~E.Source, ~J.Pending, ~step, ~land, source(s, k), book, p, D.End{})

def four(+pair: M.Pairing, +w: Bool, +raw: U32) -> F.Four:
  F.slots(I.square(raw, 1n), I.square(raw, 7n), I.square(raw, 13n), w, I.first_kind(pair),
    I.square(raw, 19n), I.second_color(pair, w), I.second_kind(pair))

def exact(+pair: M.Pairing, +w: Bool, +raw: U32) ->
    {B.expand(F.as4(four(pair, w, raw))) == cells(pair, w, raw) : C.Board}:
  F.four_exact(I.square(raw, 1n), I.square(raw, 7n), I.square(raw, 13n), w, I.first_kind(pair),
    I.square(raw, 19n), I.second_color(pair, w), I.second_kind(pair))

def decoded(+s: D.Layout, +k: A.Key) ->
    {C.board(P.expand(E.position(s, k))) == board(source(s, k)) : C.Board}:
  match s:
    case D.Layout{+pair, +w, _}: exact(pair, w, D.raw(s, k))

def moved(+pair: M.Pairing, +w: Bool, +old: U32, +raw: U32, +a: U32, +b: U32, +z: U32, +p: P.Child,
    rule: Q.Effect(cells(pair, w, old), a, b, Target.dense(p), U32.is_eq(z, 0), False{}, Q.two(a, b)),
    +ok: {Shift.allowed(a, b, z) && shifted(a, b, old, raw) == True{} : Bool}) ->
    {Target.dense(p) == B.expand(F.as4(four(pair, w, raw))) : C.Board}:
  +plain = Shift.allowed(a, b, z)
  +fits = shifted(a, b, old, raw)
  %Equal.sym(C.Board, B.expand(F.as4(four(pair, w, raw))), cells(pair, w, raw), exact(pair, w, raw)) :
    {Target.dense(p) == _ : C.Board}
  Shift.child(cells(pair, w, old), cells(pair, w, raw), a, b, z, Target.dense(p), rule, K.and_left(plain, fits, ok),
    Shift.slots_exact(a, b, old, raw, I.square(old, 13n), I.square(old, 19n), I.square(raw, 13n), I.square(raw, 19n),
      w, I.first_kind(pair), I.second_color(pair, w), I.second_kind(pair), K.and_right(plain, fits, ok)))

def accepted(+s: D.Layout, +old: U32, +a: U32, +b: U32, +z: U32, +p: P.Child, +k: A.Key, +l: A.Key, +t: J.Pending,
    +on: Bool, rule: Q.Effect(board(E.Source{s, old}), a, b, Target.dense(p), U32.is_eq(z, 0), False{}, Q.two(a, b)),
    +eq: {confirmed(s, old, a, b, z, p, l) == on : Bool}) ->
    {accept(s, p, k, l, t, on) == E.indexed(s, p, k, l, t) : J.Pending}:
  match s on:
    case D.Layout{_, _, _} False{}: {==}
    case D.Layout{+pair, +w, _} True{}:
      +raw = D.raw(s, l)
      +fits = Shift.allowed(a, b, z) && shifted(a, b, old, raw)
      +onboard = D.candidates(s, l)
      +material = Weight.separate(I.square(raw,13n),I.square(raw,19n))
      +fields = Target.agrees(Three.bit(raw, 1), rights(raw), Target.header(p))
      +state = material && fields
      +valid = K.and_right(fits, onboard && state, eq)
      +tail = K.and_right(onboard,state,valid)
      Target.direct(~W.single, p, four(pair, w, raw), Three.bit(raw, 1), rights(raw), onboard, k, t,
        moved(pair, w, old, raw, a, b, z, p, rule, K.and_left(fits, onboard && state, eq)),
        K.and_left(onboard, state, valid),
        Target.enough(~W.single,cells(pair,w,raw),four(pair,w,raw),exact(pair,w,raw),
          Weight.officers(pair,w,raw,I.square(raw,13n),I.square(raw,19n),K.and_left(material,fields,tail))),
        K.and_right(material,fields,tail))

def each(+x: E.Source, +row: P.Row, +t: J.Pending, rule: Q.Rule(board(x), P.result(row))) ->
    {step(x, row, t) == E.step(x, row, t) : J.Pending}:
  match x row:
    case E.Source{+s, +old} P.Played{C.Step{+a, +b, +z}, +p, False{}}:
      +k = E.proposed(s, old, C.Step{a,b,z}, p)
      +l = D.slot_address(s, k)
      accepted(s, old, a, b, z, p, k, l, t, confirmed(s, old, a, b, z, p, l), rule, {==})
    case E.Source{_, _} P.Played{_, _, True{}}: {==}

def loaded(+s: D.Layout, +k: A.Key, +book: Targets.Table, valid: Targets.Good(64n, book)) ->
    {load(s, k, book, E.position(s, k)) == E.pending(s, D.raw(s,k), P.rows(E.position(s, k))) : J.Pending}:
  Links.loaded(~E.Source, ~E.Source, ~step, ~land, ~landed, ~E.step, ~(x => x), ~board, ~each,
    source(s, k), book, E.position(s, k), valid, decoded(s, k))
