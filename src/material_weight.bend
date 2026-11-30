import Base
import ../laws/material.bend as Material
import ./material_class.bend as M
import ../laws/move_rules.bend as C

# A pawn weighs three so a bound of two simultaneously excludes pawns and
# bounds the number of non-kings. Both supported sizes use the same invariant.
def kind(k: C.KindOfMan) -> Nat:
  match k:
    case C.King{}: 0n
    case C.Pawn{}: 3n
    case _: 1n

def weight(c: C.Cell) -> Nat:
  match c:
    case C.Vacant{}: 0n
    case C.Man{_, k}: kind(k)

def board(b: C.Board) -> Nat:
  match b:
    case Nil{}: 0n
    case c <> t: Nat.add(weight(c), board(t))

def pieces(p: C.Position) -> Nat:
  match p:
    case C.Pos{b, _, _, _, _}: board(b)

def Le(n: Nat, limit: Nat) -> Data:
  match n limit:
    case 0n _: Unit
    case 1n+n 0n: Empty
    case 1n+n 1n+k: Le(n, k)

def refl(+n: Nat) -> Le(n, n):
  match n:
    case 0n: Unit{}
    case 1n++k: refl(k)

def trans(+a: Nat, +b: Nat, +c: Nat, ab: Le(a, b), bc: Le(b, c)) -> Le(a, c):
  match a b c:
    case 0n _ _: Unit{}
    case 1n+n 0n _: Empty.absurd(Le(1n+n, c), ab)
    case 1n+n 1n+m 0n: bc
    case 1n++n 1n++m 1n++k: trans(n, m, k, ab, bc)

def weaken(+a: Nat, +b: Nat, ab: Le(a, b)) -> Le(a, 1n+b):
  match a b:
    case 0n _: Unit{}
    case 1n+n 0n: Empty.absurd(Le(n, 0n), ab)
    case 1n++n 1n++m: weaken(n, m, ab)

def plus_le(+k: Nat, +a: Nat, +b: Nat, ab: Le(a, b)) -> Le(Nat.add(k, a), Nat.add(k, b)):
  match k:
    case 0n: ab
    case 1n++p: plus_le(p, a, b, ab)

def zero_right(+a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n: {==}
    case 1n++p: Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, zero_right(p))

def succ_right(+a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n: {==}
    case 1n++p: Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 1n+b), 1n+Nat.add(p, b), succ_right(p, b))

def commute(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n: Equal.sym(Nat, Nat.add(b, 0n), b, zero_right(b))
    case 1n++p:
      Equal.trans(Nat, 1n+Nat.add(p, b), 1n+Nat.add(b, p), Nat.add(b, 1n+p),
        Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, b), Nat.add(b, p), commute(p, b)),
        Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), succ_right(b, p)))

def assoc(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n: {==}
    case 1n++n: Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.add(n, b), c), Nat.add(n, Nat.add(b, c)), assoc(n, b, c))

def swap(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(b, Nat.add(a, c)) : Nat}:
  %assoc(a, b, c) : {_ == Nat.add(b, Nat.add(a, c)) : Nat}
  %Equal.sym(Nat, Nat.add(a, b), Nat.add(b, a), commute(a, b)) : {Nat.add(_, c) == Nat.add(b, Nat.add(a, c)) : Nat}
  assoc(b, a, c)

def side(s: Material.Army) -> Nat:
  match s:
    case Material.Army{p, n, b, r, q}: (q + r + b + n + Nat.mul(p, 3n) : Nat)

def raised(+k: C.KindOfMan, +s: Material.Army) -> {side(Material.add(k, s)) == Nat.add(kind(k), side(s)) : Nat}:
  match k s:
    case C.King{} _: {==}
    case C.Queen{} Material.Army{_, _, _, _, _}: {==}
    case C.Rook{} Material.Army{+p, +n, +b, +r, +q}:
      Equal.cong(Nat, Nat, x => (x + b + n + Nat.mul(p, 3n) : Nat), Nat.add(q, 1n+r), 1n+Nat.add(q, r), succ_right(q, r))
    case C.Bishop{} Material.Army{+p, +n, +b, +r, +q}:
      +qr = Nat.add(q, r)
      Equal.cong(Nat, Nat, x => (x + n + Nat.mul(p, 3n) : Nat), Nat.add(qr, 1n+b), 1n+Nat.add(qr, b), succ_right(qr, b))
    case C.Knight{} Material.Army{+p, +n, +b, +r, +q}:
      +qrb = (q + r + b : Nat)
      Equal.cong(Nat, Nat, x => Nat.add(x, Nat.mul(p, 3n)), Nat.add(qrb, 1n+n), 1n+Nat.add(qrb, n), succ_right(qrb, n))
    case C.Pawn{} Material.Army{+p, +n, +b, +r, +q}: swap((q + r + b + n : Nat), 3n, Nat.mul(p, 3n))

def total(c: M.Class) -> Nat:
  match c:
    case M.Versus{a, b}: Nat.add(side(a), side(b))

def counts(+b: C.Board) -> {board(b) == Nat.add(side(Material.army(b, True{})), side(Material.army(b, False{}))) : Nat}:
  match b:
    case Nil{}: {==}
    case C.Vacant{} <> +t: counts(t)
    case C.Man{True{}, +k} <> +t:
      +w = Material.army(t, True{})
      +v = Material.army(t, False{})
      %Equal.sym(Nat, side(Material.add(k, w)), Nat.add(kind(k), side(w)), raised(k, w)) : {Nat.add(kind(k), board(t)) == Nat.add(_, side(v)) : Nat}
      %Equal.sym(Nat, Nat.add(Nat.add(kind(k), side(w)), side(v)), Nat.add(kind(k), Nat.add(side(w), side(v))), assoc(kind(k), side(w), side(v))) : {Nat.add(kind(k), board(t)) == _ : Nat}
      Equal.cong(Nat, Nat, x => Nat.add(kind(k), x), board(t), Nat.add(side(w), side(v)), counts(t))
    case C.Man{False{}, +k} <> +t:
      +w = Material.army(t, True{})
      +v = Material.army(t, False{})
      %Equal.sym(Nat, side(Material.add(k, v)), Nat.add(kind(k), side(v)), raised(k, v)) : {Nat.add(kind(k), board(t)) == Nat.add(side(w), _) : Nat}
      %swap(kind(k), side(w), side(v)) : {Nat.add(kind(k), board(t)) == _ : Nat}
      Equal.cong(Nat, Nat, x => Nat.add(kind(k), x), board(t), Nat.add(side(w), side(v)), counts(t))

def oriented(+reverse: Bool, +a: Material.Army, +b: Material.Army) ->
    {Nat.add(side(a), side(b)) == total(M.orient(reverse, a, b)) : Nat}:
  match reverse:
    case False{}: {==}
    case True{}: commute(side(a), side(b))

def classified(+b: C.Board, +c: M.Class, eq: {M.class_of(b) == c : M.Class}) -> {board(b) == total(c) : Nat}:
  +w = Material.army(b, True{})
  +v = Material.army(b, False{})
  %eq : {board(b) == total(_) : Nat}
  Equal.trans(Nat, board(b), Nat.add(side(w), side(v)), total(M.class_of(b)), counts(b), oriented(Cmp.is_lt(M.order(w, v)), w, v))

def single(n: Nat) -> Bool:
  match n:
    case 0n: True{}
    case 1n+0n: True{}
    case _: False{}

def small(+n: Nat, one: Le(n, 1n)) -> {single(n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+0n: {==}
    case 2n+k: Empty.absurd({False{} == True{} : Bool}, one)

def lower(+a: Nat, +b: Nat, +limit: Nat, eq: {a == b : Nat}, bound: Le(a, limit)) -> Le(b, limit):
  %eq : Le(_, limit)
  bound

def upper(+n: Nat, +a: Nat, +b: Nat, eq: {a == b : Nat}, bound: Le(n, a)) -> Le(n, b):
  %eq : Le(n, _)
  bound

def allowance(+k: Nat, +n: Nat) -> Le(n, Nat.add(k, n)):
  match k:
    case 0n: refl(n)
    case 1n++j: weaken(n, Nat.add(j, n), allowance(j, n))

def cell(b: C.Board, i: Nat) -> C.Cell:
  C.get_cell(List.get(&2, C.Cell, b, i))

def set(b: C.Board, i: Nat, c: C.Cell) -> C.Board:
  List.set(&2, C.Cell, b, i, c)

# The previous occupant pays for the replacement. The inequality also
# covers out-of-range writes, which leave the list alone.
def write(+b: C.Board, +i: Nat, +c: C.Cell) ->
    Le(Nat.add(weight(cell(b, i)), board(set(b, i, c))), Nat.add(weight(c), board(b))):
  match b i:
    case Nil{} _: Unit{}
    case +h <> +t 0n:
      +a = weight(h)
      +v = weight(c)
      upper(Nat.add(a, Nat.add(v, board(t))), Nat.add(a, Nat.add(v, board(t))), Nat.add(v, Nat.add(a, board(t))),
        swap(a, v, board(t)), refl(Nat.add(a, Nat.add(v, board(t)))))
    case +h <> +t 1n++j:
      +a = weight(h)
      +old = weight(cell(t, j))
      +v = weight(c)
      +after = board(set(t, j, c))
      %swap(a, old, after) : Le(_, Nat.add(v, Nat.add(a, board(t))))
      %swap(a, v, board(t)) : Le(Nat.add(a, Nat.add(old, after)), _)
      plus_le(a, Nat.add(old, after), Nat.add(v, board(t)), write(t, j, c))

def distinct_cell(+b: C.Board, +i: Nat, +j: Nat, +c: C.Cell, different: {cell(b, i) == cell(b, j) : C.Cell} -> Empty) ->
    {cell(set(b, i, c), j) == cell(b, j) : C.Cell}:
  match b i j:
    case Nil{} _ _: {==}
    case h <> t 0n 0n: Empty.absurd({c == h : C.Cell}, different({==}))
    case h <> t 0n 1n+k: {==}
    case h <> t 1n+k 0n: {==}
    case h <> +t 1n++a 1n++d: distinct_cell(t, a, d, c, different)

def lost(+b: C.Board, +i: Nat) -> Le(weight(cell(b, i)), board(b)):
  +old = weight(cell(b, i))
  +rest = board(set(b, i, C.Vacant{}))
  +sum = Nat.add(old, rest)
  smaller = lower(Nat.add(old, 0n), old, sum, zero_right(old), plus_le(old, 0n, rest, Unit{}))
  trans(old, sum, board(b), smaller, write(b, i, C.Vacant{}))

def relocate(+b: C.Board, +a: Nat, +d: Nat, +man: C.Cell,
             source: {weight(cell(b, a)) == weight(man) : Nat},
             target: {cell(set(b, a, C.Vacant{}), d) == cell(b, d) : C.Cell}) ->
    Le(Nat.add(weight(cell(b, d)), board(set(set(b, a, C.Vacant{}), d, man))), board(b)):
  +lifted = set(b, a, C.Vacant{})
  +after = board(set(lifted, d, man))
  %target : Le(Nat.add(weight(_), after), board(b))
  first = write(b, a, C.Vacant{})
  second = write(lifted, d, man)
  lifted_bound = upper(Nat.add(weight(cell(lifted, d)), after), Nat.add(weight(man), board(lifted)), Nat.add(weight(cell(b, a)), board(lifted)),
    Equal.cong(Nat, Nat, n => Nat.add(n, board(lifted)), weight(man), weight(cell(b, a)),
      Equal.sym(Nat, weight(cell(b, a)), weight(man), source)), second)
  trans(Nat.add(weight(cell(lifted, d)), after), Nat.add(weight(cell(b, a)), board(lifted)), board(b), lifted_bound, first)
