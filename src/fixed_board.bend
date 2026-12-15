import Base
import ../laws/move_rules.bend as C
import ./sparse_board.bend as B

# Decode the four placements in registers. Each insertion adds one
# level of storage, so none of the intermediate boards needs a list.
type Slot<-T: Data> is Data:
  Empty{n: Nat}
  Held{n: Nat, w: Bool, k: C.KindOfMan, rest: T}

def node(~T: Data, ~tail: T -> B.Board, s: Slot<T>) -> B.Board:
  match s:
    case Empty{n}: B.End{n}
    case Held{n, w, k, r}: B.Occupied{n, w, k, tail(r)}

def room(~T: Data, ~grow: T -> Slot<T>, s: Slot<T>) -> Slot<Slot<T>>:
  match s:
    case Empty{n}: Empty{n}
    case Held{n, w, k, r}: Held{n, w, k, grow(r)}

def gap(~T: Data, s: Slot<T>) -> Nat:
  match s:
    case Empty{n}: n
    case Held{n, _, _, _}: n

def change(~T: Data, ~grow: T -> Slot<T>, ~more: @+s:T -> @+i:Nat -> Bool -> C.KindOfMan -> Slot<T>,
           s: Slot<T>, before: Bool, off: Nat, +i: Nat, w: Bool, k: C.KindOfMan) -> Slot<Slot<T>>:
  match s before off:
    case Empty{n} True{} _: Held{i, w, k, Empty{Nat.sub(n, 1n+i)}}
    case Empty{n} False{} _: Empty{n}
    case Held{n, x, y, r} True{} _: Held{i, w, k, Held{Nat.sub(n, 1n+i), x, y, r}}
    case Held{n, _, _, r} False{} 0n: Held{n, w, k, grow(r)}
    case Held{n, x, y, r} False{} 1n+j: Held{n, x, y, more(r, j, w, k)}

def add(~T: Data, ~grow: T -> Slot<T>, ~more: @+s:T -> @+i:Nat -> Bool -> C.KindOfMan -> Slot<T>,
        +s: Slot<T>, +i: Nat, w: Bool, k: C.KindOfMan) -> Slot<Slot<T>>:
  +d = gap(~T, s)
  change(~T, ~grow, ~more, s, Nat.is_lt(i, d), Nat.sub(i, d), i, w, k)

def first(on: Bool, n: Nat, +i: Nat, w: Bool, k: C.KindOfMan) -> Slot<Nat>:
  match on:
    case True{}: Held{i, w, k, Nat.sub(n, 1n+i)}
    case False{}: Empty{n}

def slots1(+n: Nat, +i: Nat, w: Bool, k: C.KindOfMan) -> Slot<Nat>:
  first(Nat.is_lt(i, n), n, i, w, k)

def extra0(n: Nat) -> Slot<Nat>: Empty{n}
def extra1(s: Slot<Nat>) -> Slot<Slot<Nat>>: room(~Nat, ~extra0, s)
def extra2(s: Slot<Slot<Nat>>) -> Slot<Slot<Slot<Nat>>>: room(~Slot<Nat>, ~extra1, s)

def slots2(+s: Slot<Nat>, +i: Nat, w: Bool, k: C.KindOfMan) -> Slot<Slot<Nat>>:
  add(~Nat, ~extra0, ~slots1, s, i, w, k)

def slots3(+s: Slot<Slot<Nat>>, +i: Nat, w: Bool, k: C.KindOfMan) -> Slot<Slot<Slot<Nat>>>:
  add(~Slot<Nat>, ~extra1, ~slots2, s, i, w, k)

def slots4(+s: Slot<Slot<Slot<Nat>>>, +i: Nat, w: Bool, k: C.KindOfMan) -> Slot<Slot<Slot<Slot<Nat>>>>:
  add(~Slot<Slot<Nat>>, ~extra2, ~slots3, s, i, w, k)

def as0(n: Nat) -> B.Board: B.End{n}
def as1(s: Slot<Nat>) -> B.Board: node(~Nat, ~as0, s)
def as2(s: Slot<Slot<Nat>>) -> B.Board: node(~Slot<Nat>, ~as1, s)
def as3(s: Slot<Slot<Slot<Nat>>>) -> B.Board: node(~Slot<Slot<Nat>>, ~as2, s)
def as4(s: Slot<Slot<Slot<Slot<Nat>>>>) -> B.Board: node(~Slot<Slot<Slot<Nat>>>, ~as3, s)

def kings(w: U32, b: U32) -> Slot<Slot<Nat>>:
  slots2(slots1(64n, U32.to_nat(w), True{}, C.King{}), U32.to_nat(b), False{}, C.King{})

def men(w: U32, b: U32, a: U32, white: Bool, k: C.KindOfMan) -> Slot<Slot<Slot<Nat>>>:
  slots3(kings(w, b), U32.to_nat(a), white, k)

def three(w: U32, b: U32, a: U32, white: Bool, k: C.KindOfMan) -> B.Board:
  as3(men(w, b, a, white, k))

def Three() -> Data: Slot<Slot<Slot<Nat>>>
def Four() -> Data: Slot<Slot<Slot<Slot<Nat>>>>

def fill(w: U32, b: U32, a: U32, x: Bool, k: C.KindOfMan) -> Four:
  room(~Slot<Slot<Nat>>, ~extra2, men(w, b, a, x, k))

def slots(w: U32, b: U32, a: U32, x: Bool, k: C.KindOfMan, c: U32, y: Bool, l: C.KindOfMan) -> Four:
  slots4(men(w, b, a, x, k), U32.to_nat(c), y, l)

def four(w: U32, b: U32, a: U32, x: Bool, k: C.KindOfMan, c: U32, y: Bool, l: C.KindOfMan) -> B.Board:
  as4(slots(w, b, a, x, k, c, y, l))

type Target is Data:
  Target{board: Four, white: Bool, rights: U32, ep: U32}

# Each step has the same dense semantics as one ordinary C.put,
# including replacement and out-of-board indices.
def Placed(+t: B.Board, +i: Nat, +w: Bool, +k: C.KindOfMan, +r: B.Board) -> Data:
  {B.expand(r) == List.set(&2, C.Cell, B.expand(t), i, C.Man{w, k}) : C.Board}

def end(+n: Nat, +i: Nat, +w: Bool, +k: C.KindOfMan, +on: Bool) ->
    {as1(first(on, n, i, w, k)) == B.change(~B.rest, B.End{n}, on, Nat.sub(i, n), i, C.Man{w, k}) : B.Board}:
  match on:
    case True{}: {==}
    case False{}: {==}

def base(+n: Nat, +i: Nat, +w: Bool, +k: C.KindOfMan) ->
    Placed(B.End{n}, i, w, k, as1(slots1(n, i, w, k))):
  +c = {C.Man{w, k} : C.Cell}
  +x = as1(slots1(n, i, w, k))
  +y = B.change_one(~B.rest, B.End{n}, i, c)
  %Equal.sym(B.Board, x, y, end(n, i, w, k, Nat.is_lt(i, n))) : Placed(B.End{n}, i, w, k, _)
  B.changed(~B.rest, B.End{n}, i, c, +a => +j => B.write_exact(a, j, c, B.End{0n}))

def both(~T: Data, ~tail: T -> B.Board, s: Slot<Slot<T>>) -> B.Board:
  node(~Slot<T>, ~(r => node(~T, ~tail, r)), s)

def grown(~T: Data, ~tail: T -> B.Board, ~grow: T -> Slot<T>, +s: Slot<T>,
          ok: @+r:T -> {node(~T, ~tail, grow(r)) == tail(r) : B.Board}) ->
    {both(~T, ~tail, room(~T, ~grow, s)) == node(~T, ~tail, s) : B.Board}:
  match s:
    case Empty{_}: {==}
    case Held{+n, +w, +k, +r}:
      Equal.cong(B.Board, B.Board, t => B.Occupied{n, w, k, t}, node(~T, ~tail, grow(r)), tail(r), ok(r))

def inserted(~T: Data, ~tail: T -> B.Board, ~grow: T -> Slot<T>, ~more: @+s:T -> @+i:Nat -> Bool -> C.KindOfMan -> Slot<T>,
           +s: Slot<T>, +before: Bool, +off: Nat, +i: Nat, +w: Bool, +k: C.KindOfMan,
           grow_ok: @+r:T -> {node(~T, ~tail, grow(r)) == tail(r) : B.Board},
           more_ok: @+r:T -> @+j:Nat -> Placed(tail(r), j, w, k, node(~T, ~tail, more(r, j, w, k)))) ->
    {B.expand(both(~T, ~tail, change(~T, ~grow, ~more, s, before, off, i, w, k))) ==
     B.expand(B.change(~B.rest, node(~T, ~tail, s), before, off, i, C.Man{w, k})) : C.Board}:
  match s before off:
    case Empty{_} True{} _: {==}
    case Empty{_} False{} _: {==}
    case Held{_, _, _, _} True{} _: {==}
    case Held{+n, _, _, +r} False{} 0n:
      Equal.cong(B.Board, C.Board, t => B.expand(B.Occupied{n, w, k, t}), node(~T, ~tail, grow(r)), tail(r), grow_ok(r))
    case Held{+n, +x, +y, +r} False{} 1n++j:
      +c = {C.Man{w, k} : C.Cell}
      +u = B.expand(node(~T, ~tail, more(r, j, w, k)))
      +v = B.expand(B.rest(tail(r), j, c))
      +a = List.set(&2, C.Cell, B.expand(tail(r)), j, c)
      +eq = B.write_exact(tail(r), j, c, B.End{0n})
      Equal.cong(C.Board, C.Board, t => B.blanks(n, C.Man{x, y} <> t), u, v,
        Equal.trans(C.Board, u, a, v, more_ok(r, j), Equal.sym(C.Board, v, a, eq)))

def step(~T: Data, ~tail: T -> B.Board, ~grow: T -> Slot<T>, ~more: @+s:T -> @+i:Nat -> Bool -> C.KindOfMan -> Slot<T>,
         +s: Slot<T>, +i: Nat, +w: Bool, +k: C.KindOfMan,
         grow_ok: @+r:T -> {node(~T, ~tail, grow(r)) == tail(r) : B.Board},
         more_ok: @+r:T -> @+j:Nat -> Placed(tail(r), j, w, k, node(~T, ~tail, more(r, j, w, k))),
         length: {gap(~T, s) == B.gap(node(~T, ~tail, s)) : Nat}) ->
    Placed(node(~T, ~tail, s), i, w, k, both(~T, ~tail, add(~T, ~grow, ~more, s, i, w, k))):
  +c = {C.Man{w, k} : C.Cell}
  +t = node(~T, ~tail, s)
  +n = gap(~T, s)
  +u = both(~T, ~tail, add(~T, ~grow, ~more, s, i, w, k))
  +v = B.change(~B.rest, t, Nat.is_lt(i, n), Nat.sub(i, n), i, c)
  %Equal.sym(C.Board, B.expand(u), B.expand(v), inserted(~T, ~tail, ~grow, ~more, s, Nat.is_lt(i, n), Nat.sub(i, n), i, w, k, grow_ok, more_ok)) :
    {_ == List.set(&2, C.Cell, B.expand(t), i, c) : C.Board}
  %Equal.sym(Nat, n, B.gap(t), length) :
    Placed(t, i, w, k, B.change(~B.rest, t, Nat.is_lt(i, _), Nat.sub(i, _), i, c))
  B.changed(~B.rest, t, i, c, +a => +j => B.write_exact(a, j, c, B.End{0n}))

def same_gap(~T: Data, ~tail: T -> B.Board, +s: Slot<T>) -> {gap(~T, s) == B.gap(node(~T, ~tail, s)) : Nat}:
  match s:
    case Empty{_}: {==}
    case Held{_, _, _, _}: {==}

def second(+s: Slot<Nat>, +i: Nat, +w: Bool, +k: C.KindOfMan) -> Placed(as1(s), i, w, k, as2(slots2(s, i, w, k))):
  step(~Nat, ~as0, ~extra0, ~slots1, s, i, w, k, +r => {==}, +r => +j => base(r, j, w, k), same_gap(~Nat, ~as0, s))

def grow_one(+s: Slot<Nat>) -> {as2(extra1(s)) == as1(s) : B.Board}:
  grown(~Nat, ~as0, ~extra0, s, +r => {==})

def third(+s: Slot<Slot<Nat>>, +i: Nat, +w: Bool, +k: C.KindOfMan) -> Placed(as2(s), i, w, k, as3(slots3(s, i, w, k))):
  step(~Slot<Nat>, ~as1, ~extra1, ~slots2, s, i, w, k, +r => grow_one(r), +r => +j => second(r, j, w, k), same_gap(~Slot<Nat>, ~as1, s))

def fourth(+s: Slot<Slot<Slot<Nat>>>, +i: Nat, +w: Bool, +k: C.KindOfMan) -> Placed(as3(s), i, w, k, as4(slots4(s, i, w, k))):
  step(~Slot<Slot<Nat>>, ~as2, ~extra2, ~slots3, s, i, w, k,
    +r => grown(~Slot<Nat>, ~as1, ~extra1, r, +v => grow_one(v)),
    +r => +j => third(r, j, w, k), same_gap(~Slot<Slot<Nat>>, ~as2, s))

def royal(w: U32, b: U32) -> C.Board:
  C.put(C.put(List.replicate(C.Cell, 64n, C.Vacant{}), w, C.Man{True{}, C.King{}}), b, C.Man{False{}, C.King{}})

def kings_exact(+w: U32, +b: U32) -> {B.expand(as2(kings(w, b))) == royal(w, b) : C.Board}:
  +s = slots1(64n, U32.to_nat(w), True{}, C.King{})
  %base(64n, U32.to_nat(w), True{}, C.King{}) : {B.expand(as2(kings(w, b))) == C.put(_, b, C.Man{False{}, C.King{}}) : C.Board}
  second(s, U32.to_nat(b), False{}, C.King{})

def three_exact(+w: U32, +b: U32, +a: U32, +x: Bool, +k: C.KindOfMan) ->
    {B.expand(three(w, b, a, x, k)) == C.put(royal(w, b), a, C.Man{x, k}) : C.Board}:
  %kings_exact(w, b) : {B.expand(three(w, b, a, x, k)) == C.put(_, a, C.Man{x, k}) : C.Board}
  third(kings(w, b), U32.to_nat(a), x, k)

def four_exact(+w: U32, +b: U32, +a: U32, +x: Bool, +k: C.KindOfMan, +c: U32, +y: Bool, +l: C.KindOfMan) ->
    {B.expand(four(w, b, a, x, k, c, y, l)) == C.put(C.put(royal(w, b), a, C.Man{x, k}), c, C.Man{y, l}) : C.Board}:
  %three_exact(w, b, a, x, k) : {B.expand(four(w, b, a, x, k, c, y, l)) == C.put(_, c, C.Man{y, l}) : C.Board}
  fourth(men(w, b, a, x, k), U32.to_nat(c), y, l)

def fill_exact(+w: U32, +b: U32, +a: U32, +x: Bool, +k: C.KindOfMan) ->
    {B.expand(as4(fill(w, b, a, x, k))) == C.put(royal(w, b), a, C.Man{x, k}) : C.Board}:
  +old = three(w, b, a, x, k)
  +new = as4(fill(w, b, a, x, k))
  +eq = grown(~Slot<Slot<Nat>>, ~as2, ~extra2, men(w, b, a, x, k), +r => grown(~Slot<Nat>, ~as1, ~extra1, r, +s => grow_one(s)))
  %Equal.sym(B.Board, new, old, eq) :
    {B.expand(_) == C.put(royal(w, b), a, C.Man{x, k}) : C.Board}
  three_exact(w, b, a, x, k)
