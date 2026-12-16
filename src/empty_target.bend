import Base
import ../laws/move_rules.bend as C
import ./ray_masks.bend as M
import ./occupied_squares.bend as S
import ./sparse_board.bend as B
import ./square_range.bend as Range
import ./king_safety.bend as K
import ./kvk_move.bend as Move

# The same occupancy used for sliding paths also certifies an empty
# destination. Only possible captures need to look up the actual man.
type Query is Data:
  Query{board: C.Board, mask: M.Mask}

def absent(+q: Query, +s: U32) -> Bool:
  match q:
    case Query{t, m}: C.vacant(C.at(t, s)) || M.disjoint(m, M.square(s))

def fields(+m: M.Mask, +s: U32, +o: M.Occupancy,
           part: Range.inside(s) & ({M.disjoint(m, M.square(s)) == True{} : Bool} & {M.clear(m, o) == True{} : Bool})) ->
    {M.disjoint(m, M.square(s)) == True{} : Bool} & {M.clear(m, o) == True{} : Bool}:
  (_, proof) = part
  proof

def split(+m: M.Mask, +s: U32, +c: C.Cell, +xs: S.Men,
          ok: {M.clear(m, M.collect(S.keep(c, s, xs))) == True{} : Bool}) ->
    {C.vacant(c) || M.disjoint(m, M.square(s)) == True{} : Bool} & {M.clear(m, M.collect(xs)) == True{} : Bool}:
  match c:
    case C.Vacant{}: ({==}, ok)
    case C.Man{_, _}:
      fields(m, s, M.collect(xs), M.parts(m, s, M.collect(xs), ok))

def join(+m: M.Mask, +s: U32, +c: C.Cell, +xs: S.Men, +rest: Bool,
         ready: {C.vacant(c) || M.disjoint(m, M.square(s)) == True{} : Bool} & {M.clear(m, M.collect(xs)) == True{} : Bool},
         tail: {M.clear(m, M.collect(xs)) == True{} : Bool} -> {rest == True{} : Bool}) ->
    {(C.vacant(c) || M.disjoint(m, M.square(s))) && rest == True{} : Bool}:
  (head, ok) = ready
  Range.holds(C.vacant(c) || M.disjoint(m, M.square(s)), rest, head, tail(ok))

def all(+n: Nat, +t: C.Board, +m: M.Mask,
        ok: {M.clear(m, M.collect(S.gather(S.reference_sites(n), t, []))) == True{} : Bool}) ->
    {Range.every(~Query, ~absent, n, Query{t, m}) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n++j:
      +s = U32.from_nat(j)
      +xs = S.gather(S.reference_sites(j), t, [])
      join(m, s, C.at(t, s), xs, Range.every(~Query, ~absent, j, Query{t, m}),
        split(m, s, C.at(t, s), xs, ok), yes => all(j, t, m, yes))

def vacant(+x: C.Cell, +same: Bool, no: {Bool.not(same) == True{} : Bool}, ok: {C.vacant(x) || same == True{} : Bool}) ->
    {C.Vacant{} == x : C.Cell}:
  match x:
    case C.Vacant{}: {==}
    case C.Man{_, _}:
      Empty.absurd({C.Vacant{} == x : C.Cell},
        Move.absurd_bool(Equal.trans(Bool, False{}, same, True{}, Equal.sym(Bool, same, False{}, K.not_true(same, no)), ok)))

def scanned(+t: B.Board) ->
    {M.occupied(t) == M.collect(S.gather(S.reference_sites(64n), B.expand(t), [])) : M.Occupancy}:
  %S.occupied_exact(B.expand(t)) : {M.occupied(t) == M.collect(_) : M.Occupancy}
  %B.scanned(t, 64n, 0, []) : {M.occupied(t) == M.collect(_) : M.Occupancy}
  M.collected(t)

def masked(+m: M.Mask, +s: U32, o: M.Occupancy) -> Bool:
  M.clear(m, o) && (U32.is_lt(s, 64) && Bool.not(M.disjoint(m, m)))

def quick(+s: U32, o: M.Occupancy) -> Bool:
  masked(M.square(s),s,o)

def choose(clear: Bool, t: B.Board, s: U32) -> C.Cell:
  match clear:
    case True{}: C.Vacant{}
    case False{}: B.at(t, s)

def read(t: B.Board, +s: U32, o: M.Occupancy) -> C.Cell:
  choose(quick(s, o), t, s)

def chosen(+yes: Bool, +t: B.Board, +s: U32,
           +ok: {quick(s, M.occupied(t)) == yes : Bool}) -> {choose(yes, t, s) == B.at(t, s) : C.Cell}:
  match yes:
    case False{}: {==}
    case True{}:
      +m = M.square(s)
      +q = {Query{B.expand(t), m} : Query}
      +hit = Bool.not(M.disjoint(m, m))
      +free = M.clear(m, M.occupied(t))
      +inside = U32.is_lt(s, 64)
      +both = K.and_right(free, inside && hit, ok)
      +empty = K.and_left(free, inside && hit, ok)
      +xs = S.gather(S.reference_sites(64n), B.expand(t), [])
      +ready = Equal.trans(Bool, M.clear(m, M.collect(xs)), free, True{},
        Equal.cong(M.Occupancy, Bool, M.clear(m), M.collect(xs), M.occupied(t), Equal.sym(M.Occupancy, M.occupied(t), M.collect(xs), scanned(t))), empty)
      +all_empty = all(64n, B.expand(t), m, ready)
      +here = Range.take(~Query, ~absent, 64n, q, s, {==}, K.and_left(inside, hit, both), all_empty)
      %Equal.sym(C.Cell, B.at(t, s), C.at(B.expand(t), s), B.at_exact(t, s)) : {C.Vacant{} == _ : C.Cell}
      vacant(C.at(B.expand(t), s), M.disjoint(m, m), K.and_right(inside, hit, both), here)

def exact(+t: B.Board, +s: U32) -> {read(t, s, M.occupied(t)) == B.at(t, s) : C.Cell}:
  chosen(quick(s, M.occupied(t)), t, s, {==})
