import Base
import ./previous_mover.bend as PreviousMover
import ./fixed_safety.bend as Safety
import ../laws/move_rules.bend as C
import ./sparse_moves.bend as P
import ./sparse_board.bend as B
import ./sparse_index.bend as X
import ./fixed_board.bend as F
import ./fixed_move.bend as H
import ./four_man_sparse_index.bend as Sparse
import ./material_weight.bend as W
import ./three_man_index.bend as I

# Check the round trip against the decoded target without allocating
# either board in the common case of an ordinary move.
def compare0(a: Nat, b: Nat, ok: Bool) -> Bool: ok && Nat.is_eq(a, b)

def compare(~T: Data, ~more: T -> T -> Bool -> Bool, a: F.Slot<T>, b: F.Slot<T>, ok: Bool) -> Bool:
  match a b:
    case F.Empty{x} F.Empty{y}: ok && Nat.is_eq(x, y)
    case F.Held{x, w, k, t} F.Held{y, v, j, u}: more(t, u, ok && Nat.is_eq(x, y) && I.cells_equal(C.Man{w, k}, C.Man{v, j}))
    case _ _: False{}

def compared(~T: Data, ~tail: T -> B.Board, ~more: T -> T -> Bool -> Bool, +a: F.Slot<T>, +b: F.Slot<T>, +ok: Bool,
             next: @+t:T -> @+u:T -> @+v:Bool -> {more(t, u, v) == X.compare(tail(t), tail(u), v) : Bool}) ->
    {compare(~T, ~more, a, b, ok) == X.compare(F.node(~T, ~tail, a), F.node(~T, ~tail, b), ok) : Bool}:
  match a b:
    case F.Empty{_} F.Empty{_}: {==}
    case F.Empty{_} F.Held{_, _, _, _}: {==}
    case F.Held{_, _, _, _} F.Empty{_}: {==}
    case F.Held{+x, +w, +k, +t} F.Held{+y, +v, +j, +u}: next(t, u, ok && Nat.is_eq(x, y) && I.cells_equal(C.Man{w, k}, C.Man{v, j}))

def compare1(a: F.Slot<Nat>, b: F.Slot<Nat>, ok: Bool) -> Bool: compare(~Nat, ~compare0, a, b, ok)
def compare2(a: F.Slot<F.Slot<Nat>>, b: F.Slot<F.Slot<Nat>>, ok: Bool) -> Bool: compare(~F.Slot<Nat>, ~compare1, a, b, ok)
def compare3(a: F.Three, b: F.Three, ok: Bool) -> Bool: compare(~F.Slot<F.Slot<Nat>>, ~compare2, a, b, ok)

# Zeroing moves arrive as sparse positions. Keep the decoded side of
# the comparison inline, so a successful cache hit needs no second list.
def mixed0(a: B.Board, b: Nat, ok: Bool) -> Bool:
  match a:
    case B.End{x}: ok && Nat.is_eq(x, b)
    case B.Occupied{_, _, _, _}: False{}

def mixed_end(+a: B.Board, +b: Nat, +ok: Bool) ->
    {mixed0(a, b, ok) == X.compare(a, B.End{b}, ok) : Bool}:
  match a:
    case B.End{_}: {==}
    case B.Occupied{_, _, _, _}: {==}

def mixed(~T: Data, ~more: B.Board -> T -> Bool -> Bool, a: B.Board, b: F.Slot<T>, ok: Bool) -> Bool:
  match a b:
    case B.End{x} F.Empty{y}: ok && Nat.is_eq(x, y)
    case B.Occupied{x, w, k, t} F.Held{y, v, j, u}: more(t, u, ok && Nat.is_eq(x, y) && I.cells_equal(C.Man{w, k}, C.Man{v, j}))
    case _ _: False{}

def compared_mixed(~T: Data, ~tail: T -> B.Board, ~more: B.Board -> T -> Bool -> Bool, +a: B.Board, +b: F.Slot<T>, +ok: Bool,
                   next: @+t:B.Board -> @+u:T -> @+v:Bool -> {more(t, u, v) == X.compare(t, tail(u), v) : Bool}) ->
    {mixed(~T, ~more, a, b, ok) == X.compare(a, F.node(~T, ~tail, b), ok) : Bool}:
  match a b:
    case B.End{_} F.Empty{_}: {==}
    case B.End{_} F.Held{_, _, _, _}: {==}
    case B.Occupied{_, _, _, _} F.Empty{_}: {==}
    case B.Occupied{+x, +w, +k, +t} F.Held{+y, +v, +j, +u}: next(t, u, ok && Nat.is_eq(x, y) && I.cells_equal(C.Man{w, k}, C.Man{v, j}))

def mixed1(a: B.Board, b: F.Slot<Nat>, ok: Bool) -> Bool: mixed(~Nat, ~mixed0, a, b, ok)
def mixed2(a: B.Board, b: F.Slot<F.Slot<Nat>>, ok: Bool) -> Bool: mixed(~F.Slot<Nat>, ~mixed1, a, b, ok)
def mixed3(a: B.Board, b: F.Three, ok: Bool) -> Bool: mixed(~F.Slot<F.Slot<Nat>>, ~mixed2, a, b, ok)

def mixed_exact(+a: B.Board, +b: F.Four) ->
    {mixed(~F.Three, ~mixed3, a, b, True{}) == X.same_board(a, F.as4(b)) : Bool}:
  compared_mixed(~F.Three, ~F.as3, ~mixed3, a, b, True{}, +t => +u => +v =>
    compared_mixed(~F.Slot<F.Slot<Nat>>, ~F.as2, ~mixed2, t, u, v, +r => +s => +w =>
      compared_mixed(~F.Slot<Nat>, ~F.as1, ~mixed1, r, s, w, +x => +y => +z =>
        compared_mixed(~Nat, ~F.as0, ~mixed0, x, y, z, +m => +n => +k => mixed_end(m, n, k)))))

def matches(a: H.Board, b: F.Four) -> Bool:
  match a:
    case H.General{t}: mixed(~F.Three, ~mixed3, t, b, True{})
    case H.Inline{t}: compare(~F.Three, ~compare3, t, b, True{})

def matches_exact(+a: H.Board, +b: F.Four) -> {matches(a, b) == X.same_board(H.cells(a), F.as4(b)) : Bool}:
  match a:
    case H.General{+t}: mixed_exact(t, b)
    case H.Inline{+l}:
      compared(~F.Three, ~F.as3, ~compare3, l, b, True{}, +t => +u => +v =>
        compared(~F.Slot<F.Slot<Nat>>, ~F.as2, ~compare2, t, u, v, +r => +s => +w =>
          compared(~F.Slot<Nat>, ~F.as1, ~compare1, r, s, w, +x => +y => +z =>
            compared(~Nat, ~F.as0, ~compare0, x, y, z, +m => +n => +k => {==}))))

def equal(p: P.Child, q: F.Target) -> Bool:
  match p q:
    case P.Child{a, +w, r, e, _} F.Target{b, +v, s, d}:
      (matches(a, b) && I.yes({w == v : Bool}, I.same_bool(w, v))) && (U32.is_eq(r, s) && (U32.is_eq(e, d) && True{}))

def equal_exact(+p: P.Child, +q: F.Target) -> {equal(p, q) == X.equal(P.position(p), P.sparse(q)) : Bool}:
  match p q:
    case P.Child{+a, +w, +r, +e, _} F.Target{+b, +v, +s, +d}:
      %matches_exact(a, b) :
        {equal(p, q) == (_ && I.yes({w == v : Bool}, I.same_bool(w, v))) && (U32.is_eq(r, s) && (U32.is_eq(e, d) && True{})) : Bool}
      {==}

def count0(n: Nat, acc: Nat) -> Nat: acc

def count(~T: Data, ~more: T -> Nat -> Nat, b: F.Slot<T>, acc: Nat) -> Nat:
  match b:
    case F.Empty{_}: acc
    case F.Held{_, _, k, r}: more(r, Nat.add(acc, W.kind(k)))

def counted(~T: Data, ~tail: T -> B.Board, ~more: T -> Nat -> Nat, +b: F.Slot<T>, +acc: Nat,
            next: @+r:T -> @+n:Nat -> {more(r, n) == Sparse.count(tail(r), n) : Nat}) ->
    {count(~T, ~more, b, acc) == Sparse.count(F.node(~T, ~tail, b), acc) : Nat}:
  match b:
    case F.Empty{_}: {==}
    case F.Held{_, _, +k, +r}: next(r, Nat.add(acc, W.kind(k)))

def count1(b: F.Slot<Nat>, n: Nat) -> Nat: count(~Nat, ~count0, b, n)
def count2(b: F.Slot<F.Slot<Nat>>, n: Nat) -> Nat: count(~F.Slot<Nat>, ~count1, b, n)
def count3(b: F.Slot<F.Slot<F.Slot<Nat>>>, n: Nat) -> Nat: count(~F.Slot<F.Slot<Nat>>, ~count2, b, n)
def weight(b: F.Four) -> Nat: count(~F.Slot<F.Slot<F.Slot<Nat>>>, ~count3, b, 0n)

def weight_exact(+b: F.Four) -> {weight(b) == Sparse.weight(F.as4(b)) : Nat}:
  counted(~F.Slot<F.Slot<F.Slot<Nat>>>, ~F.as3, ~count3, b, 0n, +u => +v =>
    counted(~F.Slot<F.Slot<Nat>>, ~F.as2, ~count2, u, v, +s => +w =>
      counted(~F.Slot<Nat>, ~F.as1, ~count1, s, w, +y => +z =>
        counted(~Nat, ~F.as0, ~count0, y, z, +m => +n => {==}))))

def castle(none: Bool, r: U32, b: F.Four) -> Bool:
  match none:
    case True{}: True{}
    case False{}: Sparse.checked(False{}, r, F.as4(b))

def castle_exact(+none: Bool, +r: U32, +b: F.Four) ->
    {castle(none, r, b) == Sparse.checked(none, r, F.as4(b)) : Bool}:
  match none:
    case True{}: {==}
    case False{}: {==}

def usable(~small: Nat -> Bool, on: Bool, q: F.Target) -> Bool:
  match on q:
    case False{} _: False{}
    case True{} F.Target{+b, _, +r, _}: castle(U32.is_eq(r, 0), r, b) && Bool.not(small(weight(b)))

def inside(~small: Nat -> Bool, p: P.Position) -> Bool:
  match p:
    case P.Pos{+b, _, +r, _, _}: Sparse.castle(r, b) && Bool.not(small(Sparse.weight(b)))

def usable_exact(~small: Nat -> Bool, +on: Bool, +q: F.Target) ->
    {usable(~small, on, q) == on && inside(~small, P.sparse(q)) : Bool}:
  match on q:
    case False{} _: {==}
    case True{} F.Target{+b, _, +r, _}:
      %castle_exact(U32.is_eq(r, 0), r, b) :
        {usable(~small, on, q) == _ && Bool.not(small(Sparse.weight(F.as4(b)))) : Bool}
      %weight_exact(b) : {usable(~small, on, q) == castle(U32.is_eq(r, 0), r, b) && Bool.not(small(_)) : Bool}
      {==}

# Root positions, unlike quiet successors, still have to pass the
# previous mover check. Test the decoded slots before making a list.
def previous(q: F.Target) -> Bool:
  match q:
    case F.Target{b, w, _, _}: Safety.safe(H.Inline{b}, Bool.not(w))

def previous_exact(+q: F.Target) ->
    {previous(q) == PreviousMover.sparse(P.sparse(q)) : Bool}:
  match q:
    case F.Target{+b, +w, _, _}:
      %Equal.sym(Bool, PreviousMover.sparse(P.sparse(q)), PreviousMover.safe(P.expand(P.sparse(q))), PreviousMover.sparse_exact(P.sparse(q))) :
        {previous(q) == _ : Bool}
      Safety.safe_exact(H.Inline{b}, Bool.not(w))

def active(~small: Nat -> Bool, on: Bool, +q: F.Target) -> Bool:
  match on:
    case False{}: False{}
    case True{}: usable(~small, True{}, q) && previous(q)

def active_exact(~small: Nat -> Bool, +q: F.Target) ->
    {active(~small, True{}, q) == inside(~small, P.sparse(q)) && PreviousMover.sparse(P.sparse(q)) : Bool}:
  %usable_exact(~small, True{}, q) :
    {active(~small, True{}, q) == _ && PreviousMover.sparse(P.sparse(q)) : Bool}
  %previous_exact(q) : {active(~small, True{}, q) == usable(~small, True{}, q) && _ : Bool}
  {==}

def child(p: P.Position) -> P.Child:
  match p:
    case P.Pos{t, w, r, ep, h}: P.Child{H.General{t}, w, r, ep, h}

def restored(+p: P.Position) -> {P.position(child(p)) == p : P.Position}:
  match p:
    case P.Pos{_, _, _, _, _}: {==}

def raw(p: P.Position, q: F.Target) -> Bool: equal(child(p), q)

def raw_exact(+p: P.Position, +q: F.Target) -> {raw(p, q) == X.equal(p, P.sparse(q)) : Bool}:
  %restored(p) : {raw(p, q) == X.equal(_, P.sparse(q)) : Bool}
  equal_exact(child(p), q)
