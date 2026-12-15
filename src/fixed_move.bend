import Base
import ../laws/move_rules.bend as C
import ./sparse_board.bend as B
import ./fixed_board.bend as F

# The common case of clearing the source leaves at most three men. Keep
# them in slots and insert the landing piece without a temporary board.
# A failed conversion always uses the general board operation.
type Board is Data:
  Inline{slots: F.Four}
  General{cells: B.Board}

def cells(b: Board) -> B.Board:
  match b:
    case Inline{s}: F.as4(s)
    case General{t}: t

def Exact(~T: Data, ~tail: T -> B.Board, m: Maybe<&2, T>, t: B.Board) -> Data:
  match m:
    case None{}: Unit
    case Some{s}: {tail(s) == t : B.Board}

def front(~T: Data, n: Nat, w: Bool, k: C.KindOfMan, m: Maybe<&2, T>) -> Maybe<&2, F.Slot<T>>:
  match m:
    case None{}: None{}
    case Some{r}: Some{F.Held{n, w, k, r}}

def prefix(~T: Data, ~tail: T -> B.Board, +n: Nat, +w: Bool, +k: C.KindOfMan, +m: Maybe<&2, T>, +t: B.Board,
           ok: Exact(~T, ~tail, m, t)) ->
    Exact(~F.Slot<T>, ~(s => F.node(~T, ~tail, s)), front(~T, n, w, k, m), B.Occupied{n, w, k, t}):
  match m:
    case None{}: Unit{}
    case Some{+s}: Equal.cong(B.Board, B.Board, r => B.Occupied{n, w, k, r}, tail(s), t, ok)

def fit0(t: B.Board, d: Nat) -> Maybe<&2, Nat>:
  match t:
    case B.End{n}: Some{Nat.add(d, n)}
    case B.Occupied{_, _, _, _}: None{}

def padded0(+t: B.Board, +d: Nat) -> Exact(~Nat, ~F.as0, fit0(t, d), B.pad(d, t)):
  match t:
    case B.End{_}: {==}
    case B.Occupied{_, _, _, _}: Unit{}

def fit(~T: Data, ~more: B.Board -> Nat -> Maybe<&2, T>, t: B.Board, d: Nat) -> Maybe<&2, F.Slot<T>>:
  match t:
    case B.End{n}: Some{F.Empty{Nat.add(d, n)}}
    case B.Occupied{n, w, k, r}: front(~T, Nat.add(d, n), w, k, more(r, 0n))

def padded(~T: Data, ~tail: T -> B.Board, ~more: B.Board -> Nat -> Maybe<&2, T>, +t: B.Board, +d: Nat,
           next: @+r:B.Board -> Exact(~T, ~tail, more(r, 0n), r)) ->
    Exact(~F.Slot<T>, ~(s => F.node(~T, ~tail, s)), fit(~T, ~more, t, d), B.pad(d, t)):
  match t:
    case B.End{_}: {==}
    case B.Occupied{+n, +w, +k, +r}: prefix(~T, ~tail, Nat.add(d, n), w, k, more(r, 0n), r, next(r))

def fit1(t: B.Board, d: Nat) -> Maybe<&2, F.Slot<Nat>>: fit(~Nat, ~fit0, t, d)
def fit2(t: B.Board, d: Nat) -> Maybe<&2, F.Slot<F.Slot<Nat>>>: fit(~F.Slot<Nat>, ~fit1, t, d)
def fit3(t: B.Board, d: Nat) -> Maybe<&2, F.Three>: fit(~F.Slot<F.Slot<Nat>>, ~fit2, t, d)

def padding(~T: Data, ~tail: T -> B.Board, ~more: B.Board -> Nat -> Maybe<&2, T>, +t: B.Board,
            ok: Exact(~T, ~tail, more(t, 0n), B.pad(0n, t))) -> Exact(~T, ~tail, more(t, 0n), t):
  match t:
    case B.End{_}: ok
    case B.Occupied{_, _, _, _}: ok

def padded1(+t: B.Board, +d: Nat) -> Exact(~F.Slot<Nat>, ~F.as1, fit1(t, d), B.pad(d, t)):
  padded(~Nat, ~F.as0, ~fit0, t, d, +r => padding(~Nat, ~F.as0, ~fit0, r, padded0(r, 0n)))

def padded2(+t: B.Board, +d: Nat) -> Exact(~F.Slot<F.Slot<Nat>>, ~F.as2, fit2(t, d), B.pad(d, t)):
  padded(~F.Slot<Nat>, ~F.as1, ~fit1, t, d, +r => padding(~F.Slot<Nat>, ~F.as1, ~fit1, r, padded1(r, 0n)))

def padded3(+t: B.Board, +d: Nat) -> Exact(~F.Three, ~F.as3, fit3(t, d), B.pad(d, t)):
  padded(~F.Slot<F.Slot<Nat>>, ~F.as2, ~fit2, t, d, +r => padding(~F.Slot<F.Slot<Nat>>, ~F.as2, ~fit2, r, padded2(r, 0n)))

def last(t: B.Board, before: Bool, off: Nat) -> Maybe<&2, Nat>:
  match t before off:
    case B.Occupied{n, _, _, r} False{} 0n: fit0(r, 1n+n)
    case _ _ _: None{}

def last_exact(+t: B.Board, +i: Nat, +before: Bool, +off: Nat) ->
    Exact(~Nat, ~F.as0, last(t, before, off), B.change(~B.rest, t, before, off, i, C.Vacant{})):
  match t before off:
    case B.End{_} _ _: Unit{}
    case B.Occupied{_, _, _, _} True{} _: Unit{}
    case B.Occupied{+n, _, _, +r} False{} 0n: padded0(r, 1n+n)
    case B.Occupied{_, _, _, _} False{} 1n+_: Unit{}

def remove0(+t: B.Board, +i: Nat) -> Maybe<&2, Nat>:
  +d = B.gap(t)
  last(t, Nat.is_lt(i, d), Nat.sub(i, d))

def remove(~T: Data, ~copy: B.Board -> Nat -> Maybe<&2, F.Slot<T>>, ~more: @+t:B.Board -> @+i:Nat -> Maybe<&2, T>,
           t: B.Board, before: Bool, off: Nat) -> Maybe<&2, F.Slot<T>>:
  match t before off:
    case B.Occupied{n, _, _, r} False{} 0n: copy(r, 1n+n)
    case B.Occupied{n, w, k, r} False{} 1n+j: front(~T, n, w, k, more(r, j))
    case _ _ _: None{}

def removed(~T: Data, ~tail: T -> B.Board, ~copy: B.Board -> Nat -> Maybe<&2, F.Slot<T>>, ~more: @+t:B.Board -> @+i:Nat -> Maybe<&2, T>,
            ~next: B.Board -> Nat -> C.Cell -> B.Board, +t: B.Board, +i: Nat, +before: Bool, +off: Nat,
            fit_ok: @+r:B.Board -> @+d:Nat -> Exact(~F.Slot<T>, ~(s => F.node(~T, ~tail, s)), copy(r, d), B.pad(d, r)),
            rec_ok: @+r:B.Board -> @+j:Nat -> Exact(~T, ~tail, more(r, j), next(r, j, C.Vacant{}))) ->
    Exact(~F.Slot<T>, ~(s => F.node(~T, ~tail, s)), remove(~T, ~copy, ~more, t, before, off), B.change(~next, t, before, off, i, C.Vacant{})):
  match t before off:
    case B.End{_} _ _: Unit{}
    case B.Occupied{_, _, _, _} True{} _: Unit{}
    case B.Occupied{+n, _, _, +r} False{} 0n: fit_ok(r, 1n+n)
    case B.Occupied{+n, +w, +k, +r} False{} 1n++j:
      prefix(~T, ~tail, n, w, k, more(r, j), next(r, j, C.Vacant{}), rec_ok(r, j))

def remove1(+t: B.Board, +i: Nat) -> Maybe<&2, F.Slot<Nat>>:
  +d = B.gap(t)
  remove(~Nat, ~fit1, ~remove0, t, Nat.is_lt(i, d), Nat.sub(i, d))

def remove2(+t: B.Board, +i: Nat) -> Maybe<&2, F.Slot<F.Slot<Nat>>>:
  +d = B.gap(t)
  remove(~F.Slot<Nat>, ~fit2, ~remove1, t, Nat.is_lt(i, d), Nat.sub(i, d))

def remove3(+t: B.Board, +i: Nat) -> Maybe<&2, F.Three>:
  +d = B.gap(t)
  remove(~F.Slot<F.Slot<Nat>>, ~fit3, ~remove2, t, Nat.is_lt(i, d), Nat.sub(i, d))

def removed1(+t: B.Board, +i: Nat) -> Exact(~F.Slot<Nat>, ~F.as1, remove1(t, i), B.two(t, i, C.Vacant{})):
  +d = B.gap(t)
  removed(~Nat, ~F.as0, ~fit1, ~remove0, ~B.one, t, i, Nat.is_lt(i, d), Nat.sub(i, d),
    +r => +n => padded1(r, n), +r => +j => last_exact(r, j, Nat.is_lt(j, B.gap(r)), Nat.sub(j, B.gap(r))))

def removed2(+t: B.Board, +i: Nat) -> Exact(~F.Slot<F.Slot<Nat>>, ~F.as2, remove2(t, i), B.three(t, i, C.Vacant{})):
  +d = B.gap(t)
  removed(~F.Slot<Nat>, ~F.as1, ~fit2, ~remove1, ~B.two, t, i, Nat.is_lt(i, d), Nat.sub(i, d),
    +r => +n => padded2(r, n), +r => +j => removed1(r, j))

def removed3(+t: B.Board, +a: U32) -> Exact(~F.Three, ~F.as3, remove3(t, U32.to_nat(a)), B.put(t, a, C.Vacant{})):
  +d = B.gap(t)
  +i = U32.to_nat(a)
  removed(~F.Slot<F.Slot<Nat>>, ~F.as2, ~fit3, ~remove2, ~B.three, t, i, Nat.is_lt(i, d), Nat.sub(i, d),
    +r => +n => padded3(r, n), +r => +j => removed2(r, j))

# All candidate destinations of a man start with this same vacancy.
type Cleared is Data:
  Slots{remaining: F.Three}
  Full{remaining: B.Board}

def clear(m: Maybe<&2, F.Three>, t: B.Board, a: U32) -> Cleared:
  match m:
    case Some{s}: Slots{s}
    case None{}: Full{B.put(t, a, C.Vacant{})}

def lift(+t: B.Board, +a: U32) -> Cleared:
  clear(remove3(t, U32.to_nat(a)), t, a)

def land(start: Cleared, b: U32, c: C.Cell) -> Board:
  match start c:
    case Slots{s} C.Man{w, k}: Inline{F.slots4(s, U32.to_nat(b), w, k)}
    case Slots{s} C.Vacant{}: General{B.put(F.as3(s), b, c)}
    case Full{t} _: General{B.put(t, b, c)}

def landed(+m: Maybe<&2, F.Three>, +t: B.Board, +a: U32, +b: U32, +c: C.Cell,
           ok: Exact(~F.Three, ~F.as3, m, B.put(t, a, C.Vacant{}))) ->
    {B.expand(cells(land(clear(m, t, a), b, c))) == C.put(B.expand(B.put(t, a, C.Vacant{})), b, c) : C.Board}:
  match m c:
    case None{} _: B.put_exact(B.put(t, a, C.Vacant{}), b, c)
    case Some{+s} C.Vacant{}:
      %ok : {B.expand(cells(land(clear(m, t, a), b, c))) == C.put(B.expand(_), b, c) : C.Board}
      B.put_exact(F.as3(s), b, c)
    case Some{+s} C.Man{+w, +k}:
      %ok : {B.expand(cells(land(clear(m, t, a), b, c))) == C.put(B.expand(_), b, c) : C.Board}
      F.fourth(s, U32.to_nat(b), w, k)

def move(t: B.Board, a: U32, b: U32, c: C.Cell) -> Board:
  land(lift(t, a), b, c)

def moved(+t: B.Board, +a: U32, +b: U32, +c: C.Cell) ->
    {B.expand(cells(move(t, a, b, c))) == C.put(C.put(B.expand(t), a, C.Vacant{}), b, c) : C.Board}:
  %B.put_exact(t, a, C.Vacant{}) : {B.expand(cells(move(t, a, b, c))) == C.put(_, b, c) : C.Board}
  landed(remove3(t, U32.to_nat(a)), t, a, b, c, removed3(t, a))
