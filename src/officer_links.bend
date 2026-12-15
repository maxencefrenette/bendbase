import Base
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
type Source is Data:
  Source{layout: D.Layout, raw: U32}

def base(x: Source) -> D.Layout:
  match x:
    case Source{s, _}: s

def cells(+pair: M.Pairing, +w: Bool, +raw: U32) -> C.Board:
  Shift.slots(raw, I.square(raw, 13n), I.square(raw, 19n), w, I.first_kind(pair), I.second_color(pair, w), I.second_kind(pair))

def board(x: Source) -> C.Board:
  match x:
    case Source{D.Layout{pair, w, _}, raw}: cells(pair, w, raw)

def source(+s: D.Layout, k: A.Key) -> Source:
  Source{s, D.raw(s, k)}

def shifted(+a: U32, +b: U32, +old: U32, +raw: U32) -> Bool:
  Shift.fits(a, b, old, raw, I.square(old, 13n), I.square(old, 19n), I.square(raw, 13n), I.square(raw, 19n))

def rights(raw: U32) -> U32: U32.and(U32.shrn(raw, 25n), 15)

def confirmed(+s: D.Layout, old: U32, +a: U32, +b: U32, z: U32, p: P.Child, +l: A.Key) -> Bool:
  +raw = D.raw(s, l)
  (Shift.allowed(a, b, z) && shifted(a, b, old, raw)) &&
    (D.candidates(s, l) && Target.agrees(~W.single, Three.bit(raw, 1), rights(raw), p))

def accept(s: D.Layout, p: P.Child, k: A.Key, l: A.Key, t: J.Pending, on: Bool) -> J.Pending:
  match on:
    case True{}: D.link(~P.Position, ~P.Position, k, t)
    case False{}: E.indexed(s, p, k, l, t)

def step(x: Source, row: P.Row, t: J.Pending) -> J.Pending:
  match x row:
    case Source{+s, old} P.Played{C.Step{a, b, z}, +p, False{}}:
      +k = E.child_key(s, p)
      +l = D.slot_address(s, k)
      accept(s, p, k, l, t, confirmed(s, old, a, b, z, p, l))
    case Source{s, _} P.Played{_, _, True{}}: E.step(s, row, t)

def load(+s: D.Layout, k: A.Key, book: Targets.Table, p: P.Position) -> J.Pending:
  P.load(~Source, ~J.Pending, ~step, source(s, k), book, p, D.End{})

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
    +on: Bool, rule: Q.Effect(board(Source{s, old}), a, b, Target.dense(p), U32.is_eq(z, 0), False{}, Q.two(a, b)),
    +eq: {confirmed(s, old, a, b, z, p, l) == on : Bool}) ->
    {accept(s, p, k, l, t, on) == E.indexed(s, p, k, l, t) : J.Pending}:
  match s on:
    case D.Layout{_, _, _} False{}: {==}
    case D.Layout{+pair, +w, _} True{}:
      +raw = D.raw(s, l)
      +fits = Shift.allowed(a, b, z) && shifted(a, b, old, raw)
      +onboard = D.candidates(s, l)
      +state = Target.agrees(~W.single, Three.bit(raw, 1), rights(raw), p)
      +valid = K.and_right(fits, onboard && state, eq)
      Target.direct(~W.single, p, four(pair, w, raw), Three.bit(raw, 1), rights(raw), onboard, k, t,
        moved(pair, w, old, raw, a, b, z, p, rule, K.and_left(fits, onboard && state, eq)),
        K.and_left(onboard, state, valid), K.and_right(onboard, state, valid))

def each(+x: Source, +row: P.Row, +t: J.Pending, rule: Q.Rule(board(x), P.result(row))) ->
    {step(x, row, t) == E.step(base(x), row, t) : J.Pending}:
  match x row:
    case Source{+s, +old} P.Played{C.Step{+a, +b, +z}, +p, False{}}:
      +k = E.child_key(s, p)
      +l = D.slot_address(s, k)
      accepted(s, old, a, b, z, p, k, l, t, confirmed(s, old, a, b, z, p, l), rule, {==})
    case Source{_, _} P.Played{_, _, True{}}: {==}

def loaded(+s: D.Layout, +k: A.Key, +book: Targets.Table, valid: Targets.Good(64n, book)) ->
    {load(s, k, book, E.position(s, k)) == E.pending(s, P.rows(E.position(s, k))) : J.Pending}:
  Links.loaded(~Source, ~D.Layout, ~step, ~E.step, ~base, ~board, ~each,
    source(s, k), book, E.position(s, k), valid, decoded(s, k))
