import Base
import ../laws/move_rules.bend as C
import ./square_range.bend as R
import ./board_symmetry.bend as S
import ./material_weight.bend as W
import ./king_safety.bend as K
import ./three_man_index.bend as I
import ./kvk_move.bend as M

# A pawn can only occupy a board oriented in its direction of play.
# The weight equality keeps all material cutoffs aligned after captures.
def size(b: C.Board) -> Nat: List.length(&2, C.Cell, b)

def fits(f: U32, flip: Bool, c: C.Cell) -> Bool:
  match c:
    case C.Vacant{}: True{}
    case C.Man{_, k}: Bool.not(C.is_pawn(k)) || S.compatible(f, flip)

def Full(+b: C.Board) -> Data: {size(b) == 64n : Nat}

def index(+u: Unit, +s: U32) -> Bool: Nat.is_lt(U32.to_nat(s), 64n)

def within(+b: C.Board, +s: U32, full: Full(b), on: R.inside(s)) ->
    {Nat.is_lt(U32.to_nat(s), size(b)) == True{} : Bool}:
  %Equal.sym(Nat, size(b), 64n, full) : {Nat.is_lt(U32.to_nat(s), _) == True{} : Bool}
  R.take(~Unit, ~index, 64n, Unit{}, s, {==}, on, {==})

def length(+b: C.Board, +i: Nat, +c: C.Cell) -> {size(W.set(b, i, c)) == size(b) : Nat}:
  match b i:
    case Nil{} _: {==}
    case _ <> _ 0n: {==}
    case _ <> +t 1n++j: Equal.cong(Nat, Nat, n => 1n+n, size(W.set(t, j, c)), size(t), length(t, j, c))

def updated(+b: C.Board, +s: U32, +c: C.Cell, full: Full(b)) -> Full(C.put(b, s, c)):
  Equal.trans(Nat, size(C.put(b, s, c)), size(b), 64n, length(b, U32.to_nat(s), c), full)

def read(+b: C.Board, +i: Nat, +j: Nat, +c: C.Cell, on: {Nat.is_lt(i, size(b)) == True{} : Bool}) ->
    {W.cell(W.set(b, i, c), j) == Bool.pick(C.Cell, Nat.is_eq(i, j), c, W.cell(b, j)) : C.Cell}:
  match b i j:
    case Nil{} 0n _: Empty.absurd({W.cell([], j) == Bool.pick(C.Cell, Nat.is_eq(0n, j), c, W.cell([], j)) : C.Cell}, M.absurd_bool(on))
    case Nil{} 1n++k _: Empty.absurd({W.cell([], j) == Bool.pick(C.Cell, Nat.is_eq(1n+k, j), c, W.cell([], j)) : C.Cell}, M.absurd_bool(on))
    case _ <> _ 0n 0n: {==}
    case _ <> _ 0n 1n+_: {==}
    case _ <> _ 1n+_ 0n: {==}
    case _ <> +t 1n++x 1n++y: read(t, x, y, c, on)

def written(+b: C.Board, +i: Nat, +c: C.Cell, on: {Nat.is_lt(i, size(b)) == True{} : Bool}) ->
    {Nat.add(W.weight(W.cell(b, i)), W.board(W.set(b, i, c))) == Nat.add(W.weight(c), W.board(b)) : Nat}:
  match b i:
    case Nil{} 0n: Empty.absurd({0n == Nat.add(W.weight(c), 0n) : Nat}, M.absurd_bool(on))
    case Nil{} 1n+_: Empty.absurd({0n == Nat.add(W.weight(c), 0n) : Nat}, M.absurd_bool(on))
    case +h <> +t 0n: W.swap(W.weight(h), W.weight(c), W.board(t))
    case +h <> +t 1n++j:
      +a = W.weight(h)
      +old = W.weight(W.cell(t, j))
      +v = W.weight(c)
      +after = W.board(W.set(t, j, c))
      %W.swap(a, old, after) : {_ == Nat.add(v, Nat.add(a, W.board(t))) : Nat}
      %W.swap(a, v, W.board(t)) : {Nat.add(a, Nat.add(old, after)) == _ : Nat}
      Equal.cong(Nat, Nat, x => Nat.add(a, x), Nat.add(old, after), Nat.add(v, W.board(t)), written(t, j, c, on))

def pred(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+j: j

def cancel(+n: Nat, +x: Nat, +y: Nat, eq: {Nat.add(n, x) == Nat.add(n, y) : Nat}) -> {x == y : Nat}:
  match n:
    case 0n: eq
    case 1n++j: cancel(j, x, y, Equal.cong(Nat, Nat, pred, 1n+Nat.add(j, x), 1n+Nat.add(j, y), eq))

def color(flip: Bool, w: Bool) -> Bool: Bool.xor(flip, w)

def paint(flip: Bool, c: C.Cell) -> C.Cell:
  match c:
    case C.Vacant{}: C.Vacant{}
    case C.Man{w, k}: C.Man{color(flip, w), k}

def same_weight(+flip: Bool, +c: C.Cell) -> {W.weight(c) == W.weight(paint(flip, c)) : Nat}:
  match c:
    case C.Vacant{}: {==}
    case C.Man{_, _}: {==}

type Boards is Data:
  Boards{f: U32, flip: Bool, left: C.Board, right: C.Board}

def related(+f: U32, +flip: Bool, +a: C.Cell, b: C.Cell) -> Bool:
  fits(f, flip, a) && I.cells_equal(paint(flip, a), b)

def aligned(+p: Boards, +s: U32) -> Bool:
  match p:
    case Boards{f, flip, b, c}: related(f, flip, C.at(b, s), C.at(c, S.square(f, s)))

def Aligned(+f: U32, +flip: Bool, +a: C.Board, +b: C.Board) -> Data:
  Sigma<&2, &2, Nat, n => Sigma<&2, &2, {n == 64n : Nat}, _ =>
    {R.every(~Boards, ~aligned, n, Boards{f, flip, a, b}) == True{} : Bool}>>

def Match(+f: U32, +flip: Bool, +a: C.Board, +b: C.Board) -> Data:
  Sigma<&2, &2, Full(a), _ => Sigma<&2, &2, Full(b), _ => Sigma<&2, &2, {W.board(a) == W.board(b) : Nat}, _ => Aligned(f, flip, a, b)>>>

def cells(+f: U32, +flip: Bool, +a: C.Board, +b: C.Board, +s: U32, boards: Match(f, flip, a, b), on: R.inside(s)) ->
    {related(f, flip, C.at(a, s), C.at(b, S.square(f, s))) == True{} : Bool}:
  (_, rest) = boards
  (_, both) = rest
  (_, checked) = both
  (+n, alignment) = checked
  (eq, ok) = alignment
  R.take(~Boards, ~aligned, n, Boards{f, flip, a, b}, s, eq, on, ok)

def image(+f: U32, +flip: Bool, +x: C.Cell, +y: C.Cell, ok: {related(f, flip, x, y) == True{} : Bool}) -> {paint(flip, x) == y : C.Cell}:
  +c = paint(flip, x)
  I.witness({c == y : C.Cell}, I.same_cell(c, y), K.and_right(fits(f, flip, x), I.cells_equal(c, y), ok))

def allowed(+f: U32, +flip: Bool, +x: C.Cell, +y: C.Cell, ok: {related(f, flip, x, y) == True{} : Bool}) -> {fits(f, flip, x) == True{} : Bool}:
  K.and_left(fits(f, flip, x), I.cells_equal(paint(flip, x), y), ok)

def weight(+f: U32, +flip: Bool, +a: C.Board, +b: C.Board, boards: Match(f, flip, a, b)) ->
    {W.board(a) == W.board(b) : Nat}:
  (_, rest) = boards
  (_, both) = rest
  (counts, _) = both
  counts

def self(+c: C.Cell) -> {I.cells_equal(c, c) == True{} : Bool}:
  match c:
    case C.Vacant{}: {==}
    case C.Man{True{}, C.King{}}: {==}
    case C.Man{False{}, C.King{}}: {==}
    case C.Man{True{}, C.Pawn{}}: {==}
    case C.Man{False{}, C.Pawn{}}: {==}
    case C.Man{True{}, C.Queen{}}: {==}
    case C.Man{False{}, C.Queen{}}: {==}
    case C.Man{True{}, C.Rook{}}: {==}
    case C.Man{False{}, C.Rook{}}: {==}
    case C.Man{True{}, C.Bishop{}}: {==}
    case C.Man{False{}, C.Bishop{}}: {==}
    case C.Man{True{}, C.Knight{}}: {==}
    case C.Man{False{}, C.Knight{}}: {==}

def painted(+f: U32, +r: Bool, +c: C.Cell, ok: {fits(f, r, c) == True{} : Bool}) -> {related(f, r, c, paint(r, c)) == True{} : Bool}:
  R.holds(fits(f, r, c), I.cells_equal(paint(r, c), paint(r, c)), ok, self(paint(r, c)))

def choose(+f: U32, +hit: Bool, +r: Bool, +c: C.Cell, +x: C.Cell, +y: C.Cell,
           yes: {fits(f, r, c) == True{} : Bool}, no: {related(f, r, x, y) == True{} : Bool}) ->
    {related(f, r, Bool.pick(C.Cell, hit, c, x), Bool.pick(C.Cell, hit, paint(r, c), y)) == True{} : Bool}:
  match hit:
    case True{}: painted(f, r, c, yes)
    case False{}: no

def read_at(+a: C.Board, +s: U32, +t: U32, +c: C.Cell, full: Full(a), on: R.inside(s)) ->
    {C.at(C.put(a, s, c), t) == Bool.pick(C.Cell, S.same_index(s, t), c, C.at(a, t)) : C.Cell}:
  read(a, U32.to_nat(s), U32.to_nat(t), c, within(a, s, full, on))

def written_at(+f: U32, +g: U32, +r: Bool, +a: C.Board, +b: C.Board, +s: U32, +c: C.Cell, +t: U32,
       +ok: S.Good(f, g), +boards: Match(f, r, a, b), +on: R.inside(s), +it: R.inside(t), yes: {fits(f, r, c) == True{} : Bool}) ->
    {related(f, r, C.at(C.put(a, s, c), t), C.at(C.put(b, S.square(f, s), paint(r, c)), S.square(f, t))) == True{} : Bool}:
  (fa, rest) = boards
  (fb, _) = rest
  +u = S.square(f, s)
  +v = S.square(f, t)
  +d = paint(r, c)
  +first = Bool.pick(C.Cell, S.same_index(s, t), c, C.at(a, t))
  %Equal.sym(C.Cell, C.at(C.put(a, s, c), t), first, read_at(a, s, t, c, fa, on)) :
    {related(f, r, _, C.at(C.put(b, u, d), v)) == True{} : Bool}
  %Equal.sym(C.Cell, C.at(C.put(b, u, d), v), Bool.pick(C.Cell, S.same_index(u, v), d, C.at(b, v)), read_at(b, u, v, d, fb, S.inside(f, g, s, ok, on))) :
    {related(f, r, first, _) == True{} : Bool}
  %S.same_square(f, g, s, t, ok, on, it) :
    {related(f, r, first, Bool.pick(C.Cell, _, d, C.at(b, v))) == True{} : Bool}
  choose(f, S.same_index(s, t), r, c, C.at(a, t), C.at(b, v), yes, cells(f, r, a, b, t, boards, it))

def counted(+f: U32, +g: U32, +r: Bool, +a: C.Board, +b: C.Board, +s: U32, +c: C.Cell,
          +ok: S.Good(f, g), +boards: Match(f, r, a, b), +on: R.inside(s)) ->
    {W.board(C.put(a, s, c)) == W.board(C.put(b, S.square(f, s), paint(r, c))) : Nat}:
  (fa, rest) = boards
  (fb, both) = rest
  (eq, _) = both
  +v = S.square(f, s)
  +d = paint(r, c)
  +x = C.at(a, s)
  +y = C.at(b, v)
  +l = W.board(C.put(a, s, c))
  +h = W.board(C.put(b, v, d))
  +old = Equal.trans(Nat, W.weight(x), W.weight(paint(r, x)), W.weight(y), same_weight(r, x),
    Equal.cong(C.Cell, Nat, W.weight, paint(r, x), y, image(f, r, x, y, cells(f, r, a, b, s, boards, on))))
  +lhs = written(a, U32.to_nat(s), c, within(a, s, fa, on))
  +rhs = written(b, U32.to_nat(v), d, within(b, v, fb, S.inside(f, g, s, ok, on)))
  +mid = Equal.trans(Nat, Nat.add(W.weight(c), W.board(a)), Nat.add(W.weight(d), W.board(a)), Nat.add(W.weight(d), W.board(b)),
    Equal.cong(Nat, Nat, n => Nat.add(n, W.board(a)), W.weight(c), W.weight(d), same_weight(r, c)),
    Equal.cong(Nat, Nat, n => Nat.add(W.weight(d), n), W.board(a), W.board(b), eq))
  +right = Equal.trans(Nat, Nat.add(W.weight(x), h), Nat.add(W.weight(y), h), Nat.add(W.weight(d), W.board(b)),
    Equal.cong(Nat, Nat, n => Nat.add(n, h), W.weight(x), W.weight(y), old), rhs)
  cancel(W.weight(x), l, h, Equal.trans(Nat, Nat.add(W.weight(x), l), Nat.add(W.weight(d), W.board(b)), Nat.add(W.weight(x), h),
    Equal.trans(Nat, Nat.add(W.weight(x), l), Nat.add(W.weight(c), W.board(a)), Nat.add(W.weight(d), W.board(b)), lhs, mid),
    Equal.sym(Nat, Nat.add(W.weight(x), h), Nat.add(W.weight(d), W.board(b)), right)))

def put(+f: U32, +g: U32, +r: Bool, +a: C.Board, +b: C.Board, +s: U32, +c: C.Cell,
        +ok: S.Good(f, g), +boards: Match(f, r, a, b), +on: R.inside(s), +yes: {fits(f, r, c) == True{} : Bool}) ->
    Match(f, r, C.put(a, s, c), C.put(b, S.square(f, s), paint(r, c))):
  (fa, rest) = boards
  (fb, _) = rest
  +u = S.square(f, s)
  +d = paint(r, c)
  +p = {Boards{f, r, C.put(a, s, c), C.put(b, u, d)} : Boards}
  (updated(a, s, c, fa), (updated(b, u, d, fb), (counted(f, g, r, a, b, s, c, ok, boards, on),
    (64n, ({==}, R.prove(~Boards, ~aligned, 64n, p, {==}, +t => it => written_at(f, g, r, a, b, s, c, t, ok, boards, on, it, yes)))))))
