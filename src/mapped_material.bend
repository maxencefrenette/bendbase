import Base
import ../laws/move_rules.bend as C
import ./board_symmetry.bend as S
import ./mapped_board.bend as B
import ./square_range.bend as R
import ./three_man_material.bend as Q

# In the three-man solver, "active" means an officer is still on the board.
# Board transformations preserve this test, independently of any pawns.
def clear(+b: C.Board, +s: U32) -> Bool: Bool.not(Q.extra(C.at(b, s)))

def absent(n: Nat, +b: C.Board) -> Bool:
  match n:
    case 0n: True{}
    case 1n++j: Bool.not(Q.extra(C.get_cell(List.get(&2, C.Cell, b, j)))) && absent(j, b)

def exchange(+x: Bool, +y: Bool, +z: Bool) -> {x && (y && z) == y && (x && z) : Bool}:
  match x y:
    case False{} True{}: {==}
    case False{} False{}: {==}
    case True{} _: {==}

def first(+n: Nat, +c: C.Cell, +b: C.Board) ->
    {absent(1n+n, c <> b) == Bool.not(Q.extra(c)) && absent(n, b) : Bool}:
  match n:
    case 0n: {==}
    case 1n++j:
      +x = Bool.not(Q.extra(C.get_cell(List.get(&2, C.Cell, b, j))))
      +y = Bool.not(Q.extra(c))
      %Equal.sym(Bool, absent(1n+j, c <> b), y && absent(j, b), first(j, c, b)) : {x && _ == y && (x && absent(j, b)) : Bool}
      exchange(x, y, absent(j, b))

def de_morgan(+x: Bool, +y: Bool) -> {Bool.not(x) && Bool.not(y) == Bool.not(x || y) : Bool}:
  match x:
    case True{}: {==}
    case False{}: {==}

def scanned(+b: C.Board) -> {absent(B.size(b), b) == Bool.not(Q.has_extra(b)) : Bool}:
  match b:
    case Nil{}: {==}
    case +c <> +t:
      +x = Q.extra(c)
      +y = Q.has_extra(t)
      %de_morgan(x, y) : {absent(B.size(b), b) == _ : Bool}
      %scanned(t) : {absent(B.size(b), b) == Bool.not(x) && _ : Bool}
      first(B.size(t), c, t)

def full(+b: C.Board, eq: B.Full(b)) ->
    {R.every(~C.Board, ~clear, 64n, b) == Bool.not(Q.has_extra(b)) : Bool}:
  %eq : {absent(_, b) == Bool.not(Q.has_extra(b)) : Bool}
  scanned(b)

def same(+r: Bool, +p: C.Cell) -> {Q.extra(p) == Q.extra(B.paint(r, p)) : Bool}:
  match p:
    case C.Vacant{}: {==}
    case C.Man{_, C.King{}}: {==}
    case C.Man{_, C.Queen{}}: {==}
    case C.Man{_, C.Rook{}}: {==}
    case C.Man{_, C.Bishop{}}: {==}
    case C.Man{_, C.Knight{}}: {==}
    case C.Man{_, C.Pawn{}}: {==}

def square(+f: U32, +r: Bool, +a: C.Board, +b: C.Board, +s: U32, boards: B.Match(f, r, a, b), on: R.inside(s)) ->
    {clear(a, s) == clear(b, S.square(f, s)) : Bool}:
  +x = C.at(a, s)
  +y = C.at(b, S.square(f, s))
  %B.image(f, r, x, y, B.cells(f, r, a, b, s, boards, on)) : {clear(a, s) == Bool.not(Q.extra(_)) : Bool}
  Equal.cong(Bool, Bool, Bool.not, Q.extra(x), Q.extra(B.paint(r, x)), same(r, x))

def undo(+x: Bool) -> {Bool.not(Bool.not(x)) == x : Bool}:
  match x:
    case True{}: {==}
    case False{}: {==}

def extra(+f: U32, +g: U32, +r: Bool, +a: C.Board, +b: C.Board, ok: S.Good(f, g), +boards: B.Match(f, r, a, b)) ->
    {Q.has_extra(a) == Q.has_extra(b) : Bool}:
  (fa, rest) = boards
  (fb, _) = rest
  +l = R.every(~C.Board, ~clear, 64n, a)
  +u = R.every(~C.Board, ~clear, 64n, b)
  %undo(Q.has_extra(a)) : {_ == Q.has_extra(b) : Bool}
  %undo(Q.has_extra(b)) : {Bool.not(Bool.not(Q.has_extra(a))) == _ : Bool}
  %full(a, fa) : {Bool.not(_) == Bool.not(Bool.not(Q.has_extra(b))) : Bool}
  %full(b, fb) : {Bool.not(l) == Bool.not(_) : Bool}
  Equal.cong(Bool, Bool, Bool.not, l, u, S.permute(~C.Board, ~clear, f, g, a, b, ok, +s => on => square(f, r, a, b, s, boards, on)))
