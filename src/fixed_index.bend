import Base
import ../laws/move_rules.bend as C
import ./sparse_board.bend as B
import ./occupied_squares.bend as S
import ./fixed_board.bend as F
import ./fixed_move.bend as H

# Build an address in square order. Both the three-man and pawn encoders
# use piece bits. The officer encoder also knows the order of the pair.
def scan(~X: Data, ~step: X -> U32 -> Bool -> C.KindOfMan -> U32 -> U32, ~end: U32 -> U32,
         +ctx: X, t: B.Board, s: U32, acc: U32) -> U32:
  match t:
    case B.End{_}: end(acc)
    case B.Occupied{n, w, k, r}:
      +v = S.offset(n, s)
      scan(~X, ~step, ~end, ctx, r, U32.inc(v), step(ctx, v, w, k, acc))

def take(~X: Data, ~step: X -> U32 -> Bool -> C.KindOfMan -> U32 -> U32, ~end: U32 -> U32,
         ~T: Data, ~next: X -> T -> U32 -> U32 -> U32, +ctx: X, t: F.Slot<T>, s: U32, acc: U32) -> U32:
  match t:
    case F.Empty{_}: end(acc)
    case F.Held{n, w, k, r}:
      +v = S.offset(n, s)
      next(ctx, r, U32.inc(v), step(ctx, v, w, k, acc))

def one(~X: Data, ~step: X -> U32 -> Bool -> C.KindOfMan -> U32 -> U32, ~end: U32 -> U32,
        ctx: X, t: F.Slot<Nat>, s: U32, acc: U32) -> U32:
  take(~X, ~step, ~end, ~Nat, ~(x => b => p => a => end(a)), ctx, t, s, acc)

def two(~X: Data, ~step: X -> U32 -> Bool -> C.KindOfMan -> U32 -> U32, ~end: U32 -> U32,
        ctx: X, t: F.Slot<F.Slot<Nat>>, s: U32, acc: U32) -> U32:
  take(~X, ~step, ~end, ~F.Slot<Nat>, ~(x => b => p => a => one(~X, ~step, ~end, x, b, p, a)), ctx, t, s, acc)

def three(~X: Data, ~step: X -> U32 -> Bool -> C.KindOfMan -> U32 -> U32, ~end: U32 -> U32,
          ctx: X, t: F.Three, s: U32, acc: U32) -> U32:
  take(~X, ~step, ~end, ~F.Slot<F.Slot<Nat>>, ~(x => b => p => a => two(~X, ~step, ~end, x, b, p, a)), ctx, t, s, acc)

def read(~X: Data, ~step: X -> U32 -> Bool -> C.KindOfMan -> U32 -> U32, ~end: U32 -> U32,
         ctx: X, t: H.Board, acc: U32) -> U32:
  match t:
    case H.General{b}: scan(~X, ~step, ~end, ctx, b, 0, acc)
    case H.Inline{b}: take(~X, ~step, ~end, ~F.Three, ~(x => r => p => a => three(~X, ~step, ~end, x, r, p, a)), ctx, b, 0, acc)

def taken(~X: Data, ~step: X -> U32 -> Bool -> C.KindOfMan -> U32 -> U32, ~end: U32 -> U32,
          ~T: Data, ~tail: T -> B.Board, ~next: X -> T -> U32 -> U32 -> U32, +ctx: X, +t: F.Slot<T>, +s: U32, +acc: U32,
          ok: @+b:T -> @+p:U32 -> @+a:U32 -> {next(ctx, b, p, a) == scan(~X, ~step, ~end, ctx, tail(b), p, a) : U32}) ->
    {take(~X, ~step, ~end, ~T, ~next, ctx, t, s, acc) == scan(~X, ~step, ~end, ctx, F.node(~T, ~tail, t), s, acc) : U32}:
  match t:
    case F.Empty{_}: {==}
    case F.Held{+n, +w, +k, +r}:
      +v = S.offset(n, s)
      ok(r, U32.inc(v), step(ctx, v, w, k, acc))

def exact(~X: Data, ~step: X -> U32 -> Bool -> C.KindOfMan -> U32 -> U32, ~end: U32 -> U32,
          +ctx: X, +t: H.Board, +acc: U32) ->
    {read(~X, ~step, ~end, ctx, t, acc) == scan(~X, ~step, ~end, ctx, H.cells(t), 0, acc) : U32}:
  match t:
    case H.General{_}: {==}
    case H.Inline{+b}:
      taken(~X, ~step, ~end, ~F.Three, ~F.as3, ~(x => r => p => a => three(~X, ~step, ~end, x, r, p, a)), ctx, b, 0, acc, +c => +i => +u =>
        taken(~X, ~step, ~end, ~F.Slot<F.Slot<Nat>>, ~F.as2, ~(x => r => p => a => two(~X, ~step, ~end, x, r, p, a)), ctx, c, i, u, +d => +j => +v =>
          taken(~X, ~step, ~end, ~F.Slot<Nat>, ~F.as1, ~(x => r => p => a => one(~X, ~step, ~end, x, r, p, a)), ctx, d, j, v, +e => +l => +w =>
            taken(~X, ~step, ~end, ~Nat, ~F.as0, ~(x => r => p => a => end(a)), ctx, e, l, w, +h => +m => +z => {==}))))
