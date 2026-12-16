import Base
import ../laws/move_rules.bend as C
import ./sparse_board.bend as B
import ./occupied_squares.bend as S
import ./board_safety.bend as Safety
import ./fixed_board.bend as F
import ./fixed_move.bend as H
import ./board_attacks.bend as Lines
import ./sparse_attacks.bend as A
import ./sparse_safety.bend as Safe

# Unroll the sparse safety scan on four slots. Each slot consumes its
# leading gap and then, if still on the board, one occupied square.
def step(~X: Data, ~Y: Data, ~act: X -> U32 -> Bool -> C.KindOfMan -> Y -> Y,
         ~T: Data, ~next: @+ctx:X -> T -> Nat -> U32 -> Y -> Y,
         +ctx: X, t: F.Slot<T>, n: Nat, +s: U32, acc: Y) -> Y:
  match t n:
    case F.Empty{_} _: acc
    case F.Held{_, _, _, _} 0n: acc
    case F.Held{_, w, k, r} 1n+j: next(ctx, r, j, s, act(ctx, s, w, k, acc))

def scan(~X: Data, ~Y: Data, ~act: X -> U32 -> Bool -> C.KindOfMan -> Y -> Y,
         ~T: Data, ~next: @+ctx:X -> T -> Nat -> U32 -> Y -> Y,
         +ctx: X, +t: F.Slot<T>, +n: Nat, s: U32, acc: Y) -> Y:
  +d = F.gap(~T, t)
  step(~X, ~Y, ~act, ~T, ~next, ctx, t, Nat.sub(n, d), S.offset(Nat.min(n, d), U32.inc(s)), acc)

def scan0(~X: Data, ~Y: Data, +ctx: X, t: Nat, n: Nat, s: U32, acc: Y) -> Y: acc

def scan1(~X: Data, ~Y: Data, ~act: X -> U32 -> Bool -> C.KindOfMan -> Y -> Y, +ctx: X, t: F.Slot<Nat>, n: Nat, s: U32, acc: Y) -> Y:
  scan(~X, ~Y, ~act, ~Nat, ~(+x => b => j => p => v => scan0(~X, ~Y, x, b, j, p, v)), ctx, t, n, s, acc)

def scan2(~X: Data, ~Y: Data, ~act: X -> U32 -> Bool -> C.KindOfMan -> Y -> Y, +ctx: X, t: F.Slot<F.Slot<Nat>>, n: Nat, s: U32, acc: Y) -> Y:
  scan(~X, ~Y, ~act, ~F.Slot<Nat>, ~(+x => b => j => p => v => scan1(~X, ~Y, ~act, x, b, j, p, v)), ctx, t, n, s, acc)

def scan3(~X: Data, ~Y: Data, ~act: X -> U32 -> Bool -> C.KindOfMan -> Y -> Y, +ctx: X, t: F.Three, n: Nat, s: U32, acc: Y) -> Y:
  scan(~X, ~Y, ~act, ~F.Slot<F.Slot<Nat>>, ~(+x => b => j => p => v => scan2(~X, ~Y, ~act, x, b, j, p, v)), ctx, t, n, s, acc)

def run(~X: Data, ~Y: Data, ~act: X -> U32 -> Bool -> C.KindOfMan -> Y -> Y, ctx: X, +t: F.Four, acc: Y) -> Y:
  +d = F.gap(~F.Three, t)
  step(~X, ~Y, ~act, ~F.Three, ~(+x => b => j => p => v => scan3(~X, ~Y, ~act, x, b, j, p, v)), ctx, t, Nat.sub(64n, d), S.offset(Nat.min(64n, d), 0), acc)

def rest(~X: Data, ~Y: Data, ~act: X -> U32 -> Bool -> C.KindOfMan -> Y -> Y, ctx: X, +t: B.Board, +n: Nat, s: U32, acc: Y) -> Y:
  +d = B.gap(t)
  Safety.walk(~X, ~Y, ~act, ctx, t, Nat.sub(n, d), S.offset(Nat.min(n, d), U32.inc(s)), acc)

def stepped(~X: Data, ~Y: Data, ~act: X -> U32 -> Bool -> C.KindOfMan -> Y -> Y,
            ~T: Data, ~tail: T -> B.Board, ~next: @+ctx:X -> T -> Nat -> U32 -> Y -> Y,
            +ctx: X, +t: F.Slot<T>, +n: Nat, +s: U32, +acc: Y,
            ok: @+r:T -> @+j:Nat -> @+p:U32 -> @+v:Y -> {next(ctx, r, j, p, v) == rest(~X, ~Y, ~act, ctx, tail(r), j, p, v) : Y}) ->
    {step(~X, ~Y, ~act, ~T, ~next, ctx, t, n, s, acc) == Safety.walk(~X, ~Y, ~act, ctx, F.node(~T, ~tail, t), n, s, acc) : Y}:
  match t n:
    case F.Empty{_} _: {==}
    case F.Held{_, _, _, _} 0n: {==}
    case F.Held{_, +w, +k, +r} 1n++j: ok(r, j, s, act(ctx, s, w, k, acc))

def scanned(~X: Data, ~Y: Data, ~act: X -> U32 -> Bool -> C.KindOfMan -> Y -> Y,
            ~T: Data, ~tail: T -> B.Board, ~next: @+ctx:X -> T -> Nat -> U32 -> Y -> Y,
            +ctx: X, +t: F.Slot<T>, +n: Nat, +s: U32, +acc: Y,
            ok: @+r:T -> @+j:Nat -> @+p:U32 -> @+v:Y -> {next(ctx, r, j, p, v) == rest(~X, ~Y, ~act, ctx, tail(r), j, p, v) : Y}) ->
    {scan(~X, ~Y, ~act, ~T, ~next, ctx, t, n, s, acc) == rest(~X, ~Y, ~act, ctx, F.node(~T, ~tail, t), n, s, acc) : Y}:
  +d = F.gap(~T, t)
  %F.same_gap(~T, ~tail, t) :
    {scan(~X, ~Y, ~act, ~T, ~next, ctx, t, n, s, acc) == Safety.walk(~X, ~Y, ~act, ctx, F.node(~T, ~tail, t), Nat.sub(n, _), S.offset(Nat.min(n, _), U32.inc(s)), acc) : Y}
  stepped(~X, ~Y, ~act, ~T, ~tail, ~next, ctx, t, Nat.sub(n, d), S.offset(Nat.min(n, d), U32.inc(s)), acc, ok)

def ran(~X: Data, ~Y: Data, ~act: X -> U32 -> Bool -> C.KindOfMan -> Y -> Y, +ctx: X, +t: F.Four, +acc: Y) ->
    {run(~X, ~Y, ~act, ctx, t, acc) == Safety.run(~X, ~Y, ~act, ctx, F.as4(t), acc) : Y}:
  +d = F.gap(~F.Three, t)
  %F.same_gap(~F.Three, ~F.as3, t) :
    {run(~X, ~Y, ~act, ctx, t, acc) == Safety.walk(~X, ~Y, ~act, ctx, F.as4(t), Nat.sub(64n, _), S.offset(Nat.min(64n, _), 0), acc) : Y}
  stepped(~X, ~Y, ~act, ~F.Three, ~F.as3, ~(+x => b => j => p => v => scan3(~X, ~Y, ~act, x, b, j, p, v)), ctx, t, Nat.sub(64n, d), S.offset(Nat.min(64n, d), 0), acc, +a => +i => +s => +u =>
    scanned(~X, ~Y, ~act, ~F.Slot<F.Slot<Nat>>, ~F.as2, ~(+x => b => j => p => v => scan2(~X, ~Y, ~act, x, b, j, p, v)), ctx, a, i, s, u, +c => +l => +q => +w =>
      scanned(~X, ~Y, ~act, ~F.Slot<Nat>, ~F.as1, ~(+x => b => j => p => v => scan1(~X, ~Y, ~act, x, b, j, p, v)), ctx, c, l, q, w, +e => +m => +r => +y =>
        scanned(~X, ~Y, ~act, ~Nat, ~F.as0, ~(+x => b => j => p => v => scan0(~X, ~Y, x, b, j, p, v)), ctx, e, m, r, y, +f => +h => +z => +g => {==}))))

def visit(~X: Data, ~act: X -> U32 -> Bool -> C.KindOfMan -> Bool -> Bool, ctx: X, +t: F.Four, acc: Bool) -> Bool:
  run(~X, ~Bool, ~act, ctx, t, acc)

def visited(~X: Data, ~act: X -> U32 -> Bool -> C.KindOfMan -> Bool -> Bool, +ctx: X, +t: F.Four, +acc: Bool) ->
    {visit(~X, ~act, ctx, t, acc) == Safety.visit(~X, ~act, ctx, F.as4(t), acc) : Bool}:
  ran(~X, ~Bool, ~act, ctx, t, acc)

def agree(~X: Data, ~Y: Data, ~f: X -> U32 -> Bool -> C.KindOfMan -> Bool -> Bool, ~g: Y -> U32 -> Bool -> C.KindOfMan -> Bool -> Bool,
          ~map: X -> Y, ~eq: @+x:X -> @+a:U32 -> @+w:Bool -> @+k:C.KindOfMan -> @+v:Bool -> {f(x, a, w, k, v) == g(map(x), a, w, k, v) : Bool},
          +x: X, +t: B.Board, +n: Nat, +s: U32, +acc: Bool) ->
    {Safety.scan(~X, ~f, x, t, n, s, acc) == Safety.scan(~Y, ~g, map(x), t, n, s, acc) : Bool}:
  match t n:
    case B.End{_} _: {==}
    case B.Occupied{_, _, _, _} 0n: {==}
    case B.Occupied{_, +w, +k, +r} 1n++j:
      +d = B.gap(r)
      +m = Nat.sub(j, d)
      +a = S.offset(Nat.min(j, d), U32.inc(s))
      %eq(x, s, w, k, acc) : {Safety.scan(~X, ~f, x, t, n, s, acc) == Safety.scan(~Y, ~g, map(x), r, m, a, _) : Bool}
      agree(~X, ~Y, ~f, ~g, ~map, ~eq, x, r, m, a, f(x, s, w, k, acc))

def equivalent(~X: Data, ~Y: Data, ~f: X -> U32 -> Bool -> C.KindOfMan -> Bool -> Bool, ~g: Y -> U32 -> Bool -> C.KindOfMan -> Bool -> Bool,
          ~map: X -> Y, ~eq: @+x:X -> @+a:U32 -> @+w:Bool -> @+k:C.KindOfMan -> @+v:Bool -> {f(x, a, w, k, v) == g(map(x), a, w, k, v) : Bool},
               +x: X, +t: F.Four, +acc: Bool) ->
    {visit(~X, ~f, x, t, acc) == Safety.visit(~Y, ~g, map(x), F.as4(t), acc) : Bool}:
  +b = F.as4(t)
  +d = B.gap(b)
  Equal.trans(Bool, visit(~X, ~f, x, t, acc), Safety.visit(~X, ~f, x, b, acc), Safety.visit(~Y, ~g, map(x), b, acc),
    visited(~X, ~f, x, t, acc), agree(~X, ~Y, ~f, ~g, ~map, ~eq, x, b, Nat.sub(64n, d), S.offset(Nat.min(64n, d), 0), acc))

def line(on: Bool, t: F.Four, a: U32, b: U32) -> Bool:
  match on:
    case False{}: False{}
    case True{}: visit(~Safety.Ray, ~Safety.clear, Safety.Ray{a, b}, t, True{})

def line_exact(+on: Bool, +t: F.Four, +a: U32, +b: U32) ->
    {line(on, t, a, b) == Safety.line(on, F.as4(t), a, b) : Bool}:
  match on:
    case False{}: {==}
    case True{}: visited(~Safety.Ray, ~Safety.clear, Safety.Ray{a, b}, t, True{})

def attack(t: F.Four, w: Bool, k: C.KindOfMan, +a: U32, +b: U32) -> Bool:
  match k:
    case C.Bishop{}: line(Lines.diagonal(a, b), t, a, b)
    case C.Rook{}: line(Lines.straight(a, b), t, a, b)
    case C.Queen{}: line(Lines.queen_line(a, b), t, a, b)
    case _: A.attack([], w, k, a, b)

def threats(on: Bool, t: F.Four, w: Bool, k: C.KindOfMan, a: U32, b: U32) -> Bool:
  match on:
    case False{}: False{}
    case True{}: attack(t, w, k, a, b)

def attacks(+on: Bool, +t: F.Four, +w: Bool, +k: C.KindOfMan, +a: U32, +b: U32) ->
    {threats(on, t, w, k, a, b) == Safety.threat(on, F.as4(t), w, k, a, b) : Bool}:
  match on k:
    case False{} _: {==}
    case True{} C.Bishop{}: line_exact(Lines.diagonal(a, b), t, a, b)
    case True{} C.Rook{}: line_exact(Lines.straight(a, b), t, a, b)
    case True{} C.Queen{}: line_exact(Lines.queen_line(a, b), t, a, b)
    case True{} C.Knight{}: {==}
    case True{} C.Pawn{}: {==}
    case True{} C.King{}: {==}

type Target is Data:
  Target{board: F.Four, attacker: Bool, square: U32}

def target(p: Target) -> Safety.Target:
  match p:
    case Target{b, w, s}: Safety.Target{F.as4(b), w, s}

def inspect(p: Target, s: U32, +w: Bool, k: C.KindOfMan, v: Bool) -> Bool:
  match p:
    case Target{t, c, b}: threats(Bool.not(Bool.xor(w, c)), t, w, k, s, b) || v

def enemy(p: Target, s: U32, w: Bool, k: C.KindOfMan, v: Bool) -> Bool: inspect(p, s, w, k, v)

def inspected(+p: Target, +s: U32, +w: Bool, +k: C.KindOfMan, +v: Bool) ->
    {enemy(p, s, w, k, v) == Safety.enemy(target(p), s, w, k, v) : Bool}:
  match p:
    case Target{+t, +c, +b}:
      %attacks(Bool.not(Bool.xor(w, c)), t, w, k, s, b) : {enemy(p, s, w, k, v) == _ || v : Bool}
      {==}

def guarded(on: Bool, +t: F.Four, w: Bool, s: U32) -> Bool:
  match on:
    case False{}: True{}
    case True{}: Bool.not(visit(~Target, ~enemy, Target{t, Bool.not(w), s}, t, False{}))

def guarded_exact(+on: Bool, +t: F.Four, +w: Bool, +s: U32) ->
    {guarded(on, t, w, s) == Safety.guarded(on, F.as4(t), w, s) : Bool}:
  match on:
    case False{}: {==}
    case True{}:
      +p = {Target{t, Bool.not(w), s} : Target}
      %equivalent(~Target, ~Safety.Target, ~enemy, ~Safety.enemy, ~target, ~inspected, p, t, False{}) :
        {guarded(on, t, w, s) == Bool.not(_) : Bool}
      {==}

type Side is Data:
  Side{board: F.Four, white: Bool}

def side(a: Side) -> Safety.Side:
  match a:
    case Side{t, w}: Safety.Side{F.as4(t), w}

def king(a: Side, s: U32, c: Bool, k: C.KindOfMan, v: Bool) -> Bool:
  match a:
    case Side{t, +w}: guarded(C.owns(~C.is_king, w, C.Man{c, k}), t, w, s) && v

def guarded_king(+a: Side, +s: U32, +c: Bool, +k: C.KindOfMan, +v: Bool) ->
    {king(a, s, c, k, v) == Safety.king(side(a), s, c, k, v) : Bool}:
  match a:
    case Side{+t, +w}:
      %guarded_exact(C.owns(~C.is_king, w, C.Man{c, k}), t, w, s) : {king(a, s, c, k, v) == _ && v : Bool}
      {==}

def safe(t: H.Board, w: Bool) -> Bool:
  match t:
    case H.General{b}: Safety.safe(b, w)
    case H.Inline{+b}: visit(~Side, ~king, Side{b, w}, b, True{})

def safe_exact(+t: H.Board, +w: Bool) -> {safe(t, w) == Safe.safe(B.expand(H.cells(t)), w) : Bool}:
  match t:
    case H.General{+b}: Safety.safe_exact(b, w)
    case H.Inline{+b}:
      %Safety.safe_exact(F.as4(b), w) : {safe(t, w) == _ : Bool}
      equivalent(~Side, ~Safety.Side, ~king, ~Safety.king, ~side, ~guarded_king, Side{b, w}, b, True{})
