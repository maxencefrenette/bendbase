import Base
import ./kvk_move.bend as Move
import ../laws/laws.bend as L
import ../laws/move_rules.bend as C
import ./board_symmetry.bend as S
import ./square_range.bend as R
import ./mapped_board.bend as B
import ./symmetric_moves.bend as M
import ./move_exact.bend as E
import ./three_man_moves_fast.bend as Fast
import ./three_man_value.bend as V
import ./four_man_value.bend as F
import ./pawn_value.bend as PV
import ./pawn_moves.bend as Pawn
import ./material_weight.bend as W

# The legal moves occur in a different order after a board transformation.
# An upper bound on their maximum is a pointwise property. A loss and a
# draw are the only two bounds needed to distinguish the three WDL scores.
def within(draw: Bool, score: L.WDL) -> Bool:
  match score:
    case L.Win{}: False{}
    case L.Draw{}: draw
    case L.Loss{}: True{}

def bound(a: L.WDL, b: L.WDL) -> Bool:
  match a b:
    case L.Loss{} _: False{}
    case _ L.Loss{}: False{}
    case _ _: True{}

def impossible(+a: L.WDL, +b: L.WDL, bad: {False{} == True{} : Bool}) -> {a == b : L.WDL}:
  Empty.absurd({a == b : L.WDL}, Move.absurd_bool(bad))

def determined(+a: L.WDL, +b: L.WDL, eq: {within(bound(a, b), a) == within(bound(a, b), b) : Bool}) ->
    {a == b : L.WDL}:
  match a b:
    case L.Win{} L.Win{}: {==}
    case L.Loss{} L.Loss{}: {==}
    case L.Draw{} L.Draw{}: {==}
    case L.Loss{} L.Win{}: impossible(a, b, Equal.sym(Bool, True{}, False{}, eq))
    case L.Loss{} L.Draw{}: impossible(a, b, Equal.sym(Bool, True{}, False{}, eq))
    case L.Draw{} L.Win{}: impossible(a, b, Equal.sym(Bool, True{}, False{}, eq))
    case L.Win{} L.Loss{}: impossible(a, b, eq)
    case L.Win{} L.Draw{}: impossible(a, b, eq)
    case L.Draw{} L.Loss{}: impossible(a, b, eq)

type Layer is Data:
  Three{}
  Four{}
  Pawns{}

def score(layer: Layer, n: Nat, p: C.Position) -> L.WDL:
  match layer:
    case Three{}: V.at_depth(n, p)
    case Four{}: F.layer(n, p)
    case Pawns{}: PV.run(n, [], L.Loss{}, PV.Visit{p})

type Rule is Data:
  NoMoves{}
  Limit{layer: Layer, plies: Nat, draw: Bool}

def test(d: Rule, p: C.Position) -> Bool:
  match d:
    case NoMoves{}: False{}
    case Limit{layer, n, draw}: within(draw, L.flip(score(layer, n, p)))

def all(+d: Rule, xs: E.Rows) -> Bool:
  match xs:
    case Nil{}: True{}
    case x <> t: test(d, L.child(x)) && all(d, t)

def none(+xs: E.Rows) -> {all(NoMoves{}, xs) == L.no_moves(xs) : Bool}:
  match xs:
    case Nil{}: {==}
    case _ <> _: {==}

def assoc(+x: Bool, +y: Bool, +z: Bool) -> {x && (y && z) == (x && y) && z : Bool}:
  match x:
    case True{}: {==}
    case False{}: {==}

def appended(+d: Rule, +xs: E.Rows, +ys: E.Rows) ->
    {all(d, E.append(xs, ys)) == all(d, xs) && all(d, ys) : Bool}:
  match xs:
    case Nil{}: {==}
    case +x <> +t:
      +p = test(d, L.child(x))
      %Equal.sym(Bool, all(d, E.append(t, ys)), all(d, t) && all(d, ys), appended(d, t, ys)) :
        {p && _ == (p && all(d, t)) && all(d, ys) : Bool}
      assoc(p, all(d, t), all(d, ys))

type Moves is Data:
  From{rule: Rule, p: C.Position, source: U32}

def destination(+v: Moves, +z: U32) -> Bool:
  match v:
    case From{d, p, a}: all(d, E.promotions(p, a, z, 5n))

type Scan is Data:
  Scan{rule: Rule, p: C.Position, width: Nat}

def source(+v: Scan, +a: U32) -> Bool:
  match v:
    case Scan{d, p, width}: R.every(~Moves, ~destination, width, From{d, p, a})

def targets(+d: Rule, +p: C.Position, +a: U32, +n: Nat) ->
    {all(d, E.destinations(p, a, n)) == R.every(~Moves, ~destination, n, From{d, p, a}) : Bool}:
  match n:
    case 0n: {==}
    case 1n++j:
      +xs = E.promotions(p, a, U32.from_nat(j), 5n)
      +ys = E.destinations(p, a, j)
      %targets(d, p, a, j) : {all(d, E.append(xs, ys)) == all(d, xs) && _ : Bool}
      appended(d, xs, ys)

def origin(+d: Rule, +p: C.Position, +a: U32, +m: Nat, +xs: E.Rows, +rest: Bool, eq: {m == 64n : Nat}, ys: {all(d,xs) == rest : Bool}) ->
    {all(d, E.append(E.destinations(p, a, 64n), xs)) == source(Scan{d, p, m}, a) && rest : Bool}:
  %eq : {all(d, E.append(E.destinations(p, a, _), xs)) == source(Scan{d, p, m}, a) && rest : Bool}
  %ys : {all(d,E.append(E.destinations(p,a,m),xs)) == source(Scan{d,p,m},a) && _ : Bool}
  %targets(d,p,a,m) : {all(d,E.append(E.destinations(p,a,m),xs)) == _ && all(d,xs) : Bool}
  appended(d,E.destinations(p,a,m),xs)

def sources(+d: Rule, +p: C.Position, +n: Nat, +m: Nat, +eq: {m == 64n : Nat}) ->
    {all(d, E.sources(p, n)) == R.every(~Scan, ~source, n, Scan{d, p, m}) : Bool}:
  match n:
    case 0n: {==}
    case 1n++j:
      origin(d,p,U32.from_nat(j),m,E.sources(p,j),R.every(~Scan,~source,j,Scan{d,p,m}),eq,sources(d,p,j,m,eq))

def scanned(+d: Rule, +p: C.Position, +n: Nat, eq: {n == 64n : Nat}) ->
    {all(d, Fast.moves(p, n)) == R.every(~Scan, ~source, n, Scan{d, p, n}) : Bool}:
  match p:
    case C.Pos{_, _, _, _, _}:
      %Equal.sym(E.Rows, Fast.moves(p, n), E.moves_to(p, n), Fast.exact(p, n)) :
        {all(d, _) == R.every(~Scan, ~source, n, Scan{d, p, n}) : Bool}
      sources(d, p, n, n, eq)

def Preserves(+f: U32, +r: Bool, +d: Rule) -> Type:
  @+p:C.Position -> @+q:C.Position -> M.Next(f, r, p, q) -> {test(d, p) == test(d, q) : Bool}

def alike(+f: U32, +r: Bool, +d: Rule, +xs: E.Rows, +ys: E.Rows, step: Preserves(f, r, d), pair: M.Alike(f, r, xs, ys)) ->
    {all(d, xs) == all(d, ys) : Bool}:
  match xs ys:
    case Nil{} Nil{}: {==}
    case +x <> Nil{} +y <> Nil{}:
      Equal.cong(Bool, Bool, v => v && True{}, test(d, L.child(x)), test(d, L.child(y)), step(L.child(x), L.child(y), pair))
    case Nil{} _ <> _: Empty.absurd({all(d, xs) == all(d, ys) : Bool}, pair)
    case _ <> _ Nil{}: Empty.absurd({all(d, xs) == all(d, ys) : Bool}, pair)
    case _ <> (_ <> _) _ <> _: Empty.absurd({all(d, xs) == all(d, ys) : Bool}, pair)
    case _ <> Nil{} _ <> (_ <> _): Empty.absurd({all(d, xs) == all(d, ys) : Bool}, pair)

def tag(n: Nat) -> Pawn.Promotion:
  match n:
    case 0n: Pawn.Ordinary{}
    case 1n: Pawn.Knight{}
    case 2n: Pawn.Bishop{}
    case 3n: Pawn.Rook{}
    case _: Pawn.Queen{}

def code(+n: Nat, small: W.Le(n, 4n)) -> {Pawn.code(tag(n)) == U32.from_nat(n) : U32}:
  match n:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n+_: Empty.absurd({Pawn.code(tag(n)) == U32.from_nat(n) : U32}, small)

def reflexive(+b: Bool) -> {S.same(b, b) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

# A difference in a conjunction needs just one witness. Pass the induction
# hypothesis to the first differing promotion, or continue with the tail.
def joined(+f: U32, +r: Bool, +d: Rule, +xs: E.Rows, +ys: E.Rows, +l: E.Rows, +u: E.Rows, +same: Bool,
           eq: {S.same(all(d, xs), all(d, ys)) == same : Bool}, pair: M.Alike(f, r, xs, ys), step: Preserves(f, r, d),
           rest: Preserves(f, r, d) -> {all(d, l) == all(d, u) : Bool}) ->
    {all(d, E.append(xs, l)) == all(d, E.append(ys, u)) : Bool}:
  match same:
    case True{}:
      +x = all(d, xs)
      +y = all(d, ys)
      %Equal.sym(Bool, all(d, E.append(xs, l)), x && all(d, l), appended(d, xs, l)) : {_ == all(d, E.append(ys, u)) : Bool}
      %Equal.sym(Bool, all(d, E.append(ys, u)), y && all(d, u), appended(d, ys, u)) : {x && all(d, l) == _ : Bool}
      %S.agree(x, y, eq) : {x && all(d, l) == _ && all(d, u) : Bool}
      Equal.cong(Bool, Bool, v => x && v, all(d, l), all(d, u), rest(step))
    case False{}:
      +x = all(d, xs)
      +y = all(d, ys)
      known = Equal.cong(Bool, Bool, v => S.same(x, v), x, y, alike(f, r, d, xs, ys, step, pair))
      bad = Equal.trans(Bool, False{}, S.same(x, y), True{}, Equal.sym(Bool, S.same(x, y), False{}, eq),
        Equal.trans(Bool, S.same(x, y), S.same(x, x), True{}, Equal.sym(Bool, S.same(x, x), S.same(x, y), known), reflexive(x)))
      Empty.absurd({all(d, E.append(xs, l)) == all(d, E.append(ys, u)) : Bool}, Move.absurd_bool(bad))

def promotions(+n: Nat, +d: Rule, +f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +w: Bool, +h: Nat, +ep: U32, +a: U32, +z: U32,
               +ok: S.Good(f, g), +boards: B.Match(f, r, b, c), +ia: R.inside(a), +iz: R.inside(z), +small: W.Le(n, 5n), step: Preserves(f, r, d)) ->
    {all(d, E.promotions(M.position(b, w, h, ep), a, z, n)) ==
     all(d, E.promotions(M.position(c, B.color(r, w), h, S.ep(f, ep)), S.square(f, a), S.square(f, z), n)) : Bool}:
  match n:
    case 0n: {==}
    case 1n++j:
      +p = M.position(b, w, h, ep)
      +q = M.position(c, B.color(r, w), h, S.ep(f, ep))
      +x = S.square(f, a)
      +y = S.square(f, z)
      +m = Pawn.code(tag(j))
      +l = E.promotions(p, a, z, j)
      +u = E.promotions(q, x, y, j)
      +xs = C.reference(p, C.Step{a, z, m})
      +ys = C.reference(q, C.Step{x, y, m})
      %code(j, small) :
        {all(d, E.append(C.reference(p, C.Step{a, z, _}), l)) == all(d, E.append(C.reference(q, C.Step{x, y, _}), u)) : Bool}
      joined(f, r, d, xs, ys, l, u, S.same(all(d, xs), all(d, ys)), {==},
        M.same_move(f, g, r, b, c, w, h, ep, a, z, tag(j), ok, boards, ia, iz), step,
        next => promotions(j, d, f, g, r, b, c, w, h, ep, a, z, ok, boards, ia, iz, W.weaken(j, 4n, small), next))

def complete(+n: Nat, +p: C.Position, eq: {n == 64n : Nat}) ->
    {V.moves(p) == Fast.moves(p, n) : E.Rows}:
  %Equal.sym(Nat, n, 64n, eq) : {V.moves(p) == Fast.moves(p, _) : E.Rows}
  Fast.all_exact(p)

def identified(+d: Rule, +p: C.Position, +n: Nat, +eq: {n == 64n : Nat}) ->
    {all(d, V.moves(p)) == R.every(~Scan, ~source, n, Scan{d, p, n}) : Bool}:
  %Equal.sym(E.Rows, V.moves(p), Fast.moves(p, n), complete(n, p, eq)) :
    {all(d, _) == R.every(~Scan, ~source, n, Scan{d, p, n}) : Bool}
  scanned(d, p, n, eq)

def preserved(+f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +w: Bool, +h: Nat, +ep: U32, +d: Rule,
              +ok: S.Good(f, g), +boards: B.Match(f, r, b, c), step: Preserves(f, r, d)) ->
    {all(d, V.moves(M.position(b, w, h, ep))) == all(d, V.moves(M.position(c, B.color(r, w), h, S.ep(f, ep)))) : Bool}:
  (+n, cert) = ok
  (+eq, _) = cert
  +p = M.position(b, w, h, ep)
  +q = M.position(c, B.color(r, w), h, S.ep(f, ep))
  %Equal.sym(Bool, all(d, V.moves(p)), R.every(~Scan, ~source, n, Scan{d, p, n}), identified(d, p, n, eq)) :
    {_ == all(d, V.moves(q)) : Bool}
  %Equal.sym(Bool, all(d, V.moves(q)), R.every(~Scan, ~source, n, Scan{d, q, n}), identified(d, q, n, eq)) :
    {R.every(~Scan, ~source, n, Scan{d, p, n}) == _ : Bool}
  S.range(~Scan, ~source, f, g, Scan{d, p, n}, Scan{d, q, n}, ok, n, eq, +a => +ia =>
    S.range(~Moves, ~destination, f, g, From{d, p, a}, From{d, q, S.square(f, a)}, ok, n, eq, +z => +iz =>
      promotions(5n, d, f, g, r, b, c, w, h, ep, a, z, ok, boards, ia, iz, Unit{}, step)))

def empty(+f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +w: Bool, +h: Nat, +ep: U32,
          ok: S.Good(f, g), boards: B.Match(f, r, b, c)) ->
    {L.no_moves(V.moves(M.position(b, w, h, ep))) == L.no_moves(V.moves(M.position(c, B.color(r, w), h, S.ep(f, ep)))) : Bool}:
  +p = V.moves(M.position(b, w, h, ep))
  +q = V.moves(M.position(c, B.color(r, w), h, S.ep(f, ep)))
  %none(p) : {_ == L.no_moves(q) : Bool}
  %none(q) : {all(NoMoves{}, p) == _ : Bool}
  preserved(f, g, r, b, c, w, h, ep, NoMoves{}, ok, boards, +x => +y => _ => {==})

def better(+x: L.WDL, +y: L.WDL, +d: Bool) -> {within(d, L.better(x, y)) == within(d, x) && within(d, y) : Bool}:
  match x y d:
    case L.Win{} L.Win{} _: {==}
    case L.Win{} L.Draw{} _: {==}
    case L.Win{} L.Loss{} _: {==}
    case L.Loss{} L.Win{} _: {==}
    case L.Loss{} L.Draw{} _: {==}
    case L.Loss{} L.Loss{} _: {==}
    case L.Draw{} L.Win{} True{}: {==}
    case L.Draw{} L.Draw{} True{}: {==}
    case L.Draw{} L.Loss{} True{}: {==}
    case L.Draw{} L.Win{} False{}: {==}
    case L.Draw{} L.Draw{} False{}: {==}
    case L.Draw{} L.Loss{} False{}: {==}

def fold(layer: Layer, n: Nat, xs: E.Rows, acc: L.WDL) -> L.WDL:
  match layer:
    case Four{}: F.fold(n, xs, acc)
    case Three{}: V.fold(n, xs, acc)
    case Pawns{}: PV.run(1n+n, xs, acc, PV.Fold{})

def nil(+layer: Layer, +n: Nat, +v: L.WDL) -> {fold(layer, n, [], v) == v : L.WDL}:
  match layer:
    case Four{}: F.fold_empty(n, v)
    case Three{}: V.fold_empty(n, v)
    case Pawns{}: {==}

def cons(+layer: Layer, +n: Nat, +x: C.MoveResult, +xs: E.Rows, +v: L.WDL) ->
    {fold(layer, n, x <> xs, v) == fold(layer, n, xs, L.better(v, L.flip(score(layer, n, L.child(x))))) : L.WDL}:
  match layer:
    case Four{}: F.fold_step(n, x, xs, v)
    case Three{}: V.fold_step(n, x, xs, v)
    case Pawns{}: {==}

def identity(+b: Bool) -> {b == b && True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def bounded(+layer: Layer, +n: Nat, +xs: E.Rows, +v: L.WDL, +d: Bool) ->
    {within(d, fold(layer, n, xs, v)) == within(d, v) && all(Limit{layer, n, d}, xs) : Bool}:
  match xs:
    case Nil{}:
      %Equal.sym(L.WDL, fold(layer, n, [], v), v, nil(layer, n, v)) : {within(d, _) == within(d, v) && True{} : Bool}
      identity(within(d, v))
    case +x <> +t:
      +k = {Limit{layer, n, d} : Rule}
      +a = L.flip(score(layer, n, L.child(x)))
      +u = L.better(v, a)
      +tail = all(k, t)
      %Equal.sym(L.WDL, fold(layer, n, x <> t, v), fold(layer, n, t, u), cons(layer, n, x, t, v)) :
        {within(d, _) == within(d, v) && (within(d, a) && tail) : Bool}
      %Equal.sym(Bool, within(d, v) && (within(d, a) && tail), (within(d, v) && within(d, a)) && tail, assoc(within(d, v), within(d, a), tail)) : {within(d, fold(layer, n, t, u)) == _ : Bool}
      %better(v, a, d) : {within(d, fold(layer, n, t, u)) == _ && tail : Bool}
      bounded(layer, n, t, u, d)

def Invariant(+f: U32, +r: Bool, +layer: Layer, +n: Nat) -> Type:
  @+b:C.Board -> @+c:C.Board -> @+w:Bool -> @+h:Nat -> @+ep:U32 -> B.Match(f, r, b, c) ->
    {score(layer, n, M.position(b, w, h, ep)) == score(layer, n, M.position(c, B.color(r, w), h, S.ep(f, ep))) : L.WDL}

def transfer(+f: U32, +r: Bool, +layer: Layer, +n: Nat, +draw: Bool, +p: C.Position, +q: C.Position,
             pair: M.Next(f, r, p, q), ih: Invariant(f, r, layer, n)) ->
    {test(Limit{layer, n, draw}, p) == test(Limit{layer, n, draw}, q) : Bool}:
  match p q:
    case C.Pos{+b, +w, _, +ep, +h} C.Pos{+c, _, _, _, _}:
      (boards, eqs) = pair
      (left, right) = eqs
      +x = M.position(b, w, h, ep)
      +y = M.position(c, B.color(r, w), h, S.ep(f, ep))
      +d = {Limit{layer, n, draw} : Rule}
      %Equal.sym(C.Position, p, x, left) : {test(d, _) == test(d, q) : Bool}
      %Equal.sym(C.Position, q, y, right) : {test(d, x) == test(d, _) : Bool}
      Equal.cong(L.WDL, Bool, u => within(draw, L.flip(u)), score(layer, n, x), score(layer, n, y), ih(b, c, w, h, ep, boards))

def maxima(+layer: Layer, +n: Nat, +xs: E.Rows, +ys: E.Rows, +d: Bool,
           same: {all(Limit{layer, n, d}, xs) == all(Limit{layer, n, d}, ys) : Bool}) ->
    {within(d, fold(layer, n, xs, L.Loss{})) == within(d, fold(layer, n, ys, L.Loss{})) : Bool}:
  +k = {Limit{layer, n, d} : Rule}
  +x = within(d, fold(layer, n, xs, L.Loss{}))
  +y = within(d, fold(layer, n, ys, L.Loss{}))
  %Equal.sym(Bool, x, all(k, xs), bounded(layer, n, xs, L.Loss{}, d)) : {_ == y : Bool}
  %Equal.sym(Bool, y, all(k, ys), bounded(layer, n, ys, L.Loss{}, d)) : {all(k, xs) == _ : Bool}
  same

def best(+f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +w: Bool, +h: Nat, +ep: U32, +layer: Layer, +n: Nat,
         +ok: S.Good(f, g), +boards: B.Match(f, r, b, c), ih: Invariant(f, r, layer, n)) ->
    {fold(layer, n, V.moves(M.position(b, w, h, ep)), L.Loss{}) == fold(layer, n, V.moves(M.position(c, B.color(r, w), h, S.ep(f, ep))), L.Loss{}) : L.WDL}:
  +xs = V.moves(M.position(b, w, h, ep))
  +ys = V.moves(M.position(c, B.color(r, w), h, S.ep(f, ep)))
  +l = fold(layer, n, xs, L.Loss{})
  +u = fold(layer, n, ys, L.Loss{})
  +d = bound(l, u)
  determined(l, u, maxima(layer, n, xs, ys, d, preserved(f, g, r, b, c, w, h, ep, Limit{layer, n, d}, ok, boards,
    +p => +q => pair => transfer(f, r, layer, n, d, p, q, pair, ih))))
