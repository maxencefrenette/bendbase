import Base
import ../laws/move_rules.bend as C
import ./sparse_board.bend as B
import ./occupied_squares.bend as S
import ./sparse_safety.bend as Safe
import ./board_attacks.bend as A
import ./king_safety.bend as K

def clear(xs: S.Men, +a: U32, +b: U32) -> Bool:
  match xs:
    case Nil{}: True{}
    case S.Man{s, _, _} <> rest: Bool.not(C.between(a, b, s)) && clear(rest, a, b)

def range(n: Nat, +s: U32) -> Bool:
  match n:
    case 0n: U32.is_ge(s, 64)
    case 1n+j: Bool.not(U32.is_ge(s, 64)) && range(j, U32.inc(s))

def stop(+b: C.Board, +s: U32, +a: U32, +z: U32, yes: {U32.is_ge(s, 64) == True{} : Bool}) -> {C.clear(b, s, a, z) == True{} : Bool}:
  match b:
    case Nil{}: {==}
    case +c <> +t:
      %Equal.sym(Bool, U32.is_ge(s, 64), True{}, yes) : {_ || ((C.vacant(c) || Bool.not(C.between(a, z, s))) && C.clear(t, U32.inc(s), a, z)) == True{} : Bool}
      {==}

def rearrange(+x: Bool, +y: Bool, +z: Bool) -> {x && (y && z) == (y && x) && z : Bool}:
  match x y:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def step(+c: C.Cell, +s: U32, +b: C.Board, +a: U32, +z: U32, +acc: S.Men,
    off: {U32.is_ge(s, 64) == False{} : Bool}) ->
    {C.clear(b, U32.inc(s), a, z) && clear(S.keep(c, s, acc), a, z) == C.clear(c <> b, s, a, z) && clear(acc, a, z) : Bool}:
  match c:
    case C.Vacant{}:
      %Equal.sym(Bool, U32.is_ge(s, 64), False{}, off) :
        {C.clear(b, U32.inc(s), a, z) && clear(S.keep(c, s, acc), a, z) == (_ || ((True{} || Bool.not(C.between(a, z, s))) && C.clear(b, U32.inc(s), a, z))) && clear(acc, a, z) : Bool}
      {==}
    case C.Man{_, _}:
      %Equal.sym(Bool, U32.is_ge(s, 64), False{}, off) :
        {C.clear(b, U32.inc(s), a, z) && clear(S.keep(c, s, acc), a, z) == (_ || ((False{} || Bool.not(C.between(a, z, s))) && C.clear(b, U32.inc(s), a, z))) && clear(acc, a, z) : Bool}
      rearrange(C.clear(b, U32.inc(s), a, z), Bool.not(C.between(a, z, s)), clear(acc, a, z))

def collected(+n: Nat, +s: U32, +b: C.Board, +a: U32, +z: U32, +acc: S.Men, +in_range: {range(n, s) == True{} : Bool}) ->
    {clear(S.collect(n, s, b, acc), a, z) == C.clear(b, s, a, z) && clear(acc, a, z) : Bool}:
  match n b:
    case 0n _:
      %Equal.sym(Bool, C.clear(b, s, a, z), True{}, stop(b, s, a, z, in_range)) : {clear(acc, a, z) == _ && clear(acc, a, z) : Bool}
      {==}
    case 1n+_ Nil{}: {==}
    case 1n++j +c <> +t:
      +next = U32.inc(s)
      +past = U32.is_ge(s, 64)
      +xs = S.keep(c, s, acc)
      Equal.trans(Bool, clear(S.collect(j, next, t, xs), a, z), C.clear(t, next, a, z) && clear(xs, a, z), C.clear(c <> t, s, a, z) && clear(acc, a, z),
        collected(j, next, t, a, z, xs, K.and_right(Bool.not(past), range(j, next), in_range)),
        step(c, s, t, a, z, acc, K.not_true(past, K.and_left(Bool.not(past), range(j, next), in_range))))

def identity(+x: Bool) -> {x && True{} == x : Bool}:
  match x:
    case False{}: {==}
    case True{}: {==}

def clear_exact(+b: B.Board, +a: U32, +z: U32) -> {clear(B.men(b), a, z) == C.clear(B.expand(b), 0, a, z) : Bool}:
  +dense = B.expand(b)
  +v = C.clear(dense, 0, a, z)
  %Equal.sym(S.Men, B.men(b), S.occupied(dense), B.scanned(b, 64n, 0, [])) : {clear(_, a, z) == v : Bool}
  Equal.trans(Bool, clear(S.occupied(dense), a, z), v && True{}, v, collected(64n, 0, dense, a, z, [], {==}), identity(v))

# Tail-recursive scans keep the board read-only in the inner move loop.
def clear_path(xs: S.Men, +a: U32, +b: U32, open: Bool) -> Bool:
  match xs open:
    case Nil{} v: v
    case _ <> _ False{}: False{}
    case S.Man{s, _, _} <> rest True{}: clear_path(rest, a, b, Bool.not(C.between(a, b, s)))

def path_exact(+xs: S.Men, +a: U32, +b: U32, +open: Bool) ->
    {clear_path(xs, a, b, open) == open && clear(xs, a, b) : Bool}:
  match xs open:
    case Nil{} True{}: {==}
    case Nil{} False{}: {==}
    case _ <> _ False{}: {==}
    case S.Man{+s, _, _} <> +rest True{}: path_exact(rest, a, b, Bool.not(C.between(a, b, s)))

def line(on: Bool, xs: S.Men, a: U32, b: U32) -> Bool:
  match on:
    case False{}: False{}
    case True{}: clear_path(xs, a, b, True{})

def line_exact(+on: Bool, +t: B.Board, +a: U32, +b: U32) -> {line(on, B.men(t), a, b) == on && C.clear(B.expand(t), 0, a, b) : Bool}:
  match on:
    case False{}: {==}
    case True{}: Equal.trans(Bool, clear_path(B.men(t), a, b, True{}), clear(B.men(t), a, b), C.clear(B.expand(t), 0, a, b), path_exact(B.men(t), a, b, True{}), clear_exact(t, a, b))

def attack(xs: S.Men, w: Bool, k: C.KindOfMan, +a: U32, +b: U32) -> Bool:
  match k:
    case C.Bishop{}: line(A.diagonal(a, b), xs, a, b)
    case C.Rook{}: line(A.straight(a, b), xs, a, b)
    case C.Queen{}: line(A.queen_line(a, b), xs, a, b)
    case C.Knight{}: U32.is_eq(U32.mul(C.delta(C.file(a), C.file(b)), C.delta(C.rank(a), C.rank(b))), 2)
    case C.King{}: U32.is_eq(U32.max(C.delta(C.file(a), C.file(b)), C.delta(C.rank(a), C.rank(b))), 1)
    case C.Pawn{}: U32.is_eq(C.delta(C.file(a), C.file(b)), 1) && C.advance(w, a, b, 1)

def attack_exact(+t: B.Board, +w: Bool, +k: C.KindOfMan, +a: U32, +b: U32) ->
    {attack(B.men(t), w, k, a, b) == C.attacks_from(B.expand(t), w, k, a, b) : Bool}:
  match k:
    case C.Bishop{}: line_exact(A.diagonal(a, b), t, a, b)
    case C.Rook{}: line_exact(A.straight(a, b), t, a, b)
    case C.Queen{}: line_exact(A.queen_line(a, b), t, a, b)
    case C.Knight{}: {==}
    case C.King{}: {==}
    case C.Pawn{}: {==}

def threat(enemy: Bool, xs: S.Men, w: Bool, k: C.KindOfMan, a: U32, b: U32) -> Bool:
  match enemy:
    case False{}: False{}
    case True{}: attack(xs, w, k, a, b)

def threat_exact(+t: B.Board, +enemy: Bool, +w: Bool, +k: C.KindOfMan, +a: U32, +b: U32) ->
    {threat(enemy, B.men(t), w, k, a, b) == Safe.threatens(enemy, B.expand(t), w, k, a, b) : Bool}:
  match enemy:
    case False{}: {==}
    case True{}:
      Equal.trans(Bool, attack(B.men(t), w, k, a, b), C.attacks_from(B.expand(t), w, k, a, b), A.attacks(B.expand(t), w, k, a, b),
        attack_exact(t, w, k, a, b), Equal.sym(Bool, A.attacks(B.expand(t), w, k, a, b), C.attacks_from(B.expand(t), w, k, a, b), A.attacks_exact(B.expand(t), w, k, a, b)))

def threats(xs: S.Men, +all: S.Men, +w: Bool, +b: U32, found: Bool) -> Bool:
  match xs found:
    case Nil{} v: v
    case _ <> _ True{}: True{}
    case S.Man{a, +color, k} <> rest False{}:
      threats(rest, all, w, b, threat(Bool.not(Bool.xor(color, w)), all, color, k, a, b))

def threats_exact(+xs: S.Men, +t: B.Board, +w: Bool, +b: U32, +found: Bool) ->
    {threats(xs, B.men(t), w, b, found) == found || Safe.attacked(xs, B.expand(t), w, b) : Bool}:
  match xs found:
    case Nil{} True{}: {==}
    case Nil{} False{}: {==}
    case _ <> _ True{}: {==}
    case S.Man{+a, +color, +k} <> +rest False{}:
      +enemy = Bool.not(Bool.xor(color, w))
      %threat_exact(t, enemy, color, k, a, b) :
        {threats(xs, B.men(t), w, b, False{}) == _ || Safe.attacked(rest, B.expand(t), w, b) : Bool}
      threats_exact(rest, t, w, b, threat(enemy, B.men(t), color, k, a, b))

def danger(+xs: S.Men, w: Bool, s: U32) -> Bool:
  threats(xs, xs, w, s, False{})

def danger_exact(+t: B.Board, +w: Bool, +s: U32) ->
    {danger(B.men(t), w, s) == C.attacked(B.expand(t), 64n, w, s) : Bool}:
  +all = B.men(t)
  +b = B.expand(t)
  %Safe.all_attacks(b, w, s) : {danger(all, w, s) == _ : Bool}
  %B.scanned(t, 64n, 0, []) : {danger(all, w, s) == Safe.attacked(_, b, w, s) : Bool}
  threats_exact(all, t, w, s, False{})
