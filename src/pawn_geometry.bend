import Base
import ../laws/move_rules.bend as C
import ./board_symmetry.bend as S
import ./mapped_board.bend as B
import ./square_range.bend as R
import ./king_safety.bend as K
import ./kvk_move.bend as M

# Unpack the finite checks once per pair of squares in the proof.
type Facts<-f: U32, -w: Bool, -a: U32, -b: U32, -v: Bool, -x: U32, -y: U32> is Data:
  Facts{
    pawn: {S.pawn(w, a, b) == S.pawn(v, x, y) : Bool},
    straight: {S.straight(a, b) == S.straight(x, y) : Bool},
    beside_in: R.inside(C.beside(a, b)),
    beside: {S.square(f, C.beside(a, b)) == C.beside(x, y) : U32},
    start: {S.start(w, a) == S.start(v, x) : Bool},
    last: {S.last(w, b) == S.last(v, y) : Bool},
    fifth: {S.fifth(w, a) == S.fifth(v, x) : Bool},
    one: {C.advance(w, a, b, 1) == C.advance(v, x, y, 1) : Bool},
    two: {C.advance(w, a, b, 2) == C.advance(v, x, y, 2) : Bool},
    targets: {S.targets(f, w, a, b, v, x, y) == True{} : Bool}
  }

def facts(+f: U32, +g: U32, +r: Bool, +w: Bool, +a: U32, +b: U32, ok: S.Good(f, g), ia: R.inside(a), ib: R.inside(b),
          yes: {S.compatible(f, r) == True{} : Bool}) ->
    Facts<f, w, a, b, B.color(r, w), S.square(f, a), S.square(f, b)>:
  +x = S.square(f, a)
  +y = S.square(f, b)
  +v = B.color(r, w)
  +taken = S.same(S.pawn(w, a, b), S.pawn(v, x, y))
  +line = S.same(S.straight(a, b), S.straight(x, y))
  +near = U32.is_lt(C.beside(a, b), 64)
  +side = U32.is_eq(S.square(f, C.beside(a, b)), C.beside(x, y))
  +start = S.same(S.start(w, a), S.start(v, x))
  +last = S.same(S.last(w, b), S.last(v, y))
  +fifth = S.same(S.fifth(w, a), S.fifth(v, x))
  +one = S.same(C.advance(w, a, b, 1), C.advance(v, x, y, 1))
  +two = S.same(C.advance(w, a, b, 2), C.advance(v, x, y, 2))
  +cols = S.columns(f, a, b, x, y)
  +rows = S.ranks(w, a, b, v, x, y)
  +steps = S.advances(w, a, b, v, x, y)
  +ep = S.targets(f, w, a, b, v, x, y)
  +all = S.rules(f, g, r, w, a, b, ok, ia, ib, yes)
  +left = K.and_left(taken && cols, (rows && steps) && ep, all)
  +right = K.and_right(taken && cols, (rows && steps) && ep, all)
  +columns = K.and_right(taken, cols, left)
  +next = K.and_right(line, near && side, columns)
  +moves = K.and_left(rows && steps, ep, right)
  +ranks = K.and_left(rows, steps, moves)
  +back = K.and_right(start, last && fifth, ranks)
  +push = K.and_right(rows, steps, moves)
  Facts{
    S.agree(S.pawn(w, a, b), S.pawn(v, x, y), K.and_left(taken, cols, left)),
    S.agree(S.straight(a, b), S.straight(x, y), K.and_left(line, near && side, columns)),
    K.and_left(near, side, next),
    M.eq_u32(S.square(f, C.beside(a, b)), C.beside(x, y), K.and_right(near, side, next)),
    S.agree(S.start(w, a), S.start(v, x), K.and_left(start, last && fifth, ranks)),
    S.agree(S.last(w, b), S.last(v, y), K.and_left(last, fifth, back)),
    S.agree(S.fifth(w, a), S.fifth(v, x), K.and_right(last, fifth, back)),
    S.agree(C.advance(w, a, b, 1), C.advance(v, x, y, 1), K.and_left(one, two, push)),
    S.agree(C.advance(w, a, b, 2), C.advance(v, x, y, 2), K.and_right(one, two, push)),
    K.and_right(rows && steps, ep, right)
  }

def hits(+f: U32, +w: Bool, +a: U32, +b: U32, +v: Bool, +x: U32, +y: U32, p: Facts<f, w, a, b, v, x, y>) ->
    {S.pawn(w, a, b) == S.pawn(v, x, y) : Bool}:
  match p:
    case Facts{eq, _, _, _, _, _, _, _, _, _}: eq

def unequal(+s: U32, +e: U32, on: R.inside(s), off: {U32.is_lt(e, 64) == False{} : Bool}) ->
    {U32.is_eq(s, e) == False{} : Bool}:
  M.is_false(U32.is_eq(s, e), eq => M.absurd_bool(Equal.trans(Bool, False{}, U32.is_lt(e, 64), True{},
    Equal.sym(Bool, U32.is_lt(e, 64), False{}, off), Equal.trans(Bool, U32.is_lt(e, 64), U32.is_lt(s, 64), True{},
      Equal.cong(U32, Bool, x => U32.is_lt(x, 64), e, s, Equal.sym(U32, s, e, M.eq_u32(s, e, eq))), on))))

def target(+f: U32, +g: U32, +s: U32, +e: U32, +valid: Bool, ok: S.Good(f, g), +on: R.inside(s), yes: {U32.is_lt(e, 64) == valid : Bool}) ->
    {U32.is_eq(s, e) == U32.is_eq(S.square(f, s), C.choose(valid, S.square(f, e), 64)) : Bool}:
  match valid:
    case True{}: S.equal_square(f, g, s, e, ok, on, yes)
    case False{}:
      +q = S.square(f, s)
      Equal.trans(Bool, U32.is_eq(s, e), False{}, U32.is_eq(q, 64), unequal(s, e, on, yes),
        Equal.sym(Bool, U32.is_eq(q, 64), False{}, unequal(q, 64, S.inside(f, g, s, ok, on), {==})))

def route(+straight: Bool, +attack: Bool, +empty: Bool, +step: Bool, +take: Bool,
          ok: {(straight && empty && step) || (attack && take) == True{} : Bool}) ->
    {straight || attack == True{} : Bool}:
  match straight attack:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: ok

def path(+b: C.Board, +w: Bool, +ep: U32, +a: U32, +z: U32, yes: {C.pawn_step(b, w, ep, a, z) == True{} : Bool}) ->
    {S.straight(a, z) || S.pawn(w, a, z) == True{} : Bool}:
  +empty = C.vacant(C.at(b, z))
  +step = C.advance(w, a, z, 1) || (S.start(w, a) && C.advance(w, a, z, 2) && C.clear(b, 0, a, z))
  +take = Bool.not(empty) || (U32.is_eq(z, ep) && S.fifth(w, a) && C.owns(~C.is_pawn, Bool.not(w), C.at(b, C.beside(a, z))))
  route(S.straight(a, z), S.pawn(w, a, z), empty, step, take, yes)

def skipped(+f: U32, +w: Bool, +a: U32, +b: U32, +v: Bool, +x: U32, +y: U32, p: Facts<f, w, a, b, v, x, y>,
           yes: {S.straight(a, b) || S.pawn(w, a, b) == True{} : Bool}) ->
    {S.ep(f, S.skipped(w, a, b)) == S.skipped(v, x, y) : U32}:
  match p:
    case Facts{_, _, _, _, _, _, _, _, _, t}:
      +q = S.ep(f, S.skipped(w, a, b))
      +u = S.skipped(v, x, y)
      +path = S.straight(a, b) || S.pawn(w, a, b)
      M.eq_u32(q, u, Equal.trans(Bool, U32.is_eq(q, u), S.targets(f, w, a, b, v, x, y), True{},
        Equal.cong(Bool, Bool, k => Bool.not(k) || U32.is_eq(q, u), True{}, path, Equal.sym(Bool, path, True{}, yes)), t))
