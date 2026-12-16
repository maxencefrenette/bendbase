import Base
import ../laws/move_rules.bend as C
import ./occupied_squares.bend as S
import ./sparse_board.bend as B
import ./sparse_safety.bend as Safe
import ./sparse_attacks.bend as A
import ./board_attacks.bend as Lines

# A child board is checked exactly once. Scan it in place instead of
# allocating a second list of its occupied squares for every legal move.
def fold(~X: Data, ~step: X -> U32 -> Bool -> C.KindOfMan -> Bool -> Bool,
         +ctx: X, xs: S.Men, acc: Bool) -> Bool:
  match xs:
    case Nil{}: acc
    case S.Man{s, w, k} <> rest: step(ctx, s, w, k, fold(~X, ~step, ctx, rest, acc))

def walk(~X: Data, ~Y: Data, ~step: X -> U32 -> Bool -> C.KindOfMan -> Y -> Y,
         +ctx: X, t: B.Board, n: Nat, +s: U32, acc: Y) -> Y:
  match t n:
    case B.End{_} _: acc
    case B.Occupied{_, _, _, _} 0n: acc
    case B.Occupied{_, w, k, +r} 1n++j:
      +d = B.gap(r)
      walk(~X, ~Y, ~step, ctx, r, Nat.sub(j, d), S.offset(Nat.min(j, d), U32.inc(s)), step(ctx, s, w, k, acc))

def scan(~X: Data, ~step: X -> U32 -> Bool -> C.KindOfMan -> Bool -> Bool,
         +ctx: X, t: B.Board, n: Nat, +s: U32, acc: Bool) -> Bool:
  walk(~X, ~Bool, ~step, ctx, t, n, s, acc)

def scanned(~X: Data, ~step: X -> U32 -> Bool -> C.KindOfMan -> Bool -> Bool,
            +ctx: X, +t: B.Board, +n: Nat, +s: U32, +xs: S.Men, +acc: Bool) ->
    {scan(~X, ~step, ctx, t, n, s, fold(~X, ~step, ctx, xs, acc)) == fold(~X, ~step, ctx, B.collect(t, n, s, xs), acc) : Bool}:
  match t n:
    case B.End{_} _: {==}
    case B.Occupied{_, _, _, _} 0n: {==}
    case B.Occupied{_, +w, +k, +r} 1n++j:
      +d = B.gap(r)
      scanned(~X, ~step, ctx, r, Nat.sub(j, d), S.offset(Nat.min(j, d), U32.inc(s)), S.Man{s, w, k} <> xs, acc)

def run(~X: Data, ~Y: Data, ~step: X -> U32 -> Bool -> C.KindOfMan -> Y -> Y, ctx: X, +t: B.Board, acc: Y) -> Y:
  +d = B.gap(t)
  walk(~X, ~Y, ~step, ctx, t, Nat.sub(64n, d), S.offset(Nat.min(64n, d), 0), acc)

def visit(~X: Data, ~step: X -> U32 -> Bool -> C.KindOfMan -> Bool -> Bool, ctx: X, +t: B.Board, acc: Bool) -> Bool:
  run(~X, ~Bool, ~step, ctx, t, acc)

def visited(~X: Data, ~step: X -> U32 -> Bool -> C.KindOfMan -> Bool -> Bool, +ctx: X, +t: B.Board, +acc: Bool) ->
    {visit(~X, ~step, ctx, t, acc) == fold(~X, ~step, ctx, B.men(t), acc) : Bool}:
  +d = B.gap(t)
  scanned(~X, ~step, ctx, t, Nat.sub(64n, d), S.offset(Nat.min(64n, d), 0), [], acc)

type Ray is Data:
  Ray{a: U32, b: U32}

def clear(ray: Ray, s: U32, w: Bool, k: C.KindOfMan, rest: Bool) -> Bool:
  match ray:
    case Ray{a, b}: Bool.not(C.between(a, b, s)) && rest

def cleared(+a: U32, +b: U32, +xs: S.Men) ->
    {fold(~Ray, ~clear, Ray{a, b}, xs, True{}) == A.clear(xs, a, b) : Bool}:
  match xs:
    case Nil{}: {==}
    case S.Man{+s, _, _} <> +rest:
      %cleared(a, b, rest) : {fold(~Ray, ~clear, Ray{a, b}, xs, True{}) == Bool.not(C.between(a, b, s)) && _ : Bool}
      {==}

def line(on: Bool, t: B.Board, a: U32, b: U32) -> Bool:
  match on:
    case False{}: False{}
    case True{}: visit(~Ray, ~clear, Ray{a, b}, t, True{})

def line_exact(+on: Bool, +t: B.Board, +a: U32, +b: U32) ->
    {line(on, t, a, b) == A.line(on, B.men(t), a, b) : Bool}:
  match on:
    case False{}: {==}
    case True{}:
      +v = line(True{}, t, a, b)
      +xs = B.men(t)
      %Equal.sym(Bool, A.clear_path(xs, a, b, True{}), A.clear(xs, a, b), A.path_exact(xs, a, b, True{})) :
        {v == _ : Bool}
      %cleared(a, b, xs) : {v == _ : Bool}
      visited(~Ray, ~clear, Ray{a, b}, t, True{})

def attack(t: B.Board, w: Bool, k: C.KindOfMan, +a: U32, +b: U32) -> Bool:
  match k:
    case C.Bishop{}: line(Lines.diagonal(a, b), t, a, b)
    case C.Rook{}: line(Lines.straight(a, b), t, a, b)
    case C.Queen{}: line(Lines.queen_line(a, b), t, a, b)
    case _: A.attack([], w, k, a, b)

def attacks(+t: B.Board, +w: Bool, +k: C.KindOfMan, +a: U32, +b: U32) ->
    {attack(t, w, k, a, b) == A.attack(B.men(t), w, k, a, b) : Bool}:
  match k:
    case C.Bishop{}: line_exact(Lines.diagonal(a, b), t, a, b)
    case C.Rook{}: line_exact(Lines.straight(a, b), t, a, b)
    case C.Queen{}: line_exact(Lines.queen_line(a, b), t, a, b)
    case C.Knight{}: {==}
    case C.Pawn{}: {==}
    case C.King{}: {==}

type Target is Data:
  Target{board: B.Board, attacker: Bool, square: U32}

def threat(on: Bool, t: B.Board, w: Bool, k: C.KindOfMan, a: U32, b: U32) -> Bool:
  match on:
    case False{}: False{}
    case True{}: attack(t, w, k, a, b)

def threat_exact(+on: Bool, +t: B.Board, +w: Bool, +k: C.KindOfMan, +a: U32, +b: U32) ->
    {threat(on, t, w, k, a, b) == Safe.threatens(on, B.expand(t), w, k, a, b) : Bool}:
  match on:
    case False{}: {==}
    case True{}:
      %A.threat_exact(t, True{}, w, k, a, b) : {threat(True{}, t, w, k, a, b) == _ : Bool}
      attacks(t, w, k, a, b)

def inspect(p: Target, s: U32, +w: Bool, k: C.KindOfMan, rest: Bool) -> Bool:
  match p:
    case Target{t, color, b}: threat(Bool.not(Bool.xor(w, color)), t, w, k, s, b) || rest

def enemy(p: Target, s: U32, w: Bool, k: C.KindOfMan, rest: Bool) -> Bool: inspect(p, s, w, k, rest)

def danger(+t: B.Board, w: Bool, b: U32) -> Bool:
  visit(~Target, ~enemy, Target{t, w, b}, t, False{})

def attacked(+t: B.Board, +w: Bool, +b: U32, +xs: S.Men) ->
    {fold(~Target, ~enemy, Target{t, w, b}, xs, False{}) == Safe.attacked(xs, B.expand(t), w, b) : Bool}:
  match xs:
    case Nil{}: {==}
    case S.Man{+s, +v, +k} <> +rest:
      +on = Bool.not(Bool.xor(v, w))
      +q = fold(~Target, ~enemy, Target{t, w, b}, xs, False{})
      %threat_exact(on, t, v, k, s, b) : {q == _ || Safe.attacked(rest, B.expand(t), w, b) : Bool}
      %attacked(t, w, b, rest) : {q == threat(on, t, v, k, s, b) || _ : Bool}
      {==}

type Side is Data:
  Side{board: B.Board, white: Bool}

def guarded(on: Bool, t: B.Board, w: Bool, s: U32) -> Bool:
  match on:
    case False{}: True{}
    case True{}: Bool.not(danger(t, Bool.not(w), s))

def king(p: Side, s: U32, color: Bool, k: C.KindOfMan, rest: Bool) -> Bool:
  match p:
    case Side{t, +w}: guarded(C.owns(~C.is_king, w, C.Man{color, k}), t, w, s) && rest

def guarded_exact(+on: Bool, +t: B.Board, +w: Bool, +s: U32) ->
    {guarded(on, t, w, s) == Safe.king_safe(on, B.men(t), B.expand(t), w, s) : Bool}:
  match on:
    case False{}: {==}
    case True{}:
      +v = Bool.not(w)
      %attacked(t, v, s, B.men(t)) : {guarded(True{}, t, w, s) == Bool.not(_) : Bool}
      %visited(~Target, ~enemy, Target{t, v, s}, t, False{}) : {guarded(True{}, t, w, s) == Bool.not(_) : Bool}
      {==}

def kings(+t: B.Board, +w: Bool, +xs: S.Men) ->
    {fold(~Side, ~king, Side{t, w}, xs, True{}) == Safe.kings(xs, B.men(t), B.expand(t), w) : Bool}:
  match xs:
    case Nil{}: {==}
    case S.Man{+s, +v, +k} <> +rest:
      +on = C.owns(~C.is_king, w, C.Man{v, k})
      +q = fold(~Side, ~king, Side{t, w}, xs, True{})
      %guarded_exact(on, t, w, s) : {q == _ && Safe.kings(rest, B.men(t), B.expand(t), w) : Bool}
      %kings(t, w, rest) : {q == guarded(on, t, w, s) && _ : Bool}
      {==}

def safe(+t: B.Board, w: Bool) -> Bool: visit(~Side, ~king, Side{t, w}, t, True{})

def safe_exact(+t: B.Board, +w: Bool) -> {safe(t, w) == Safe.safe(B.expand(t), w) : Bool}:
  %B.scanned(t, 64n, 0, []) : {safe(t, w) == Safe.kings(_, _, B.expand(t), w) : Bool}
  %kings(t, w, B.men(t)) : {safe(t, w) == _ : Bool}
  visited(~Side, ~king, Side{t, w}, t, True{})
