import Base
import ../laws/move_rules.bend as C
import ./four_man_index.bend as I
import ./four_man_graph.bend as D
import ./four_man_symmetry.bend as X
import ./four_man_material.bend as M
import ./mapped_board.bend as B
import ./board_symmetry.bend as S
import ./king_safety.bend as K
import ./kvk_move.bend as Move
import ./table_address.bend as A

# With no castling, two features of the material affect the address
# checks. The officers can change places only when they are identical
# and on the same side. Turning the board over also exchanges colors.
def home(p: M.Pairing, w: Nat) -> D.Layout: D.Layout{p, True{}, w}
def away(p: M.Pairing, w: Nat, r: Bool) -> D.Layout: D.Layout{p, Bool.not(r), w}

def officer(+f: U32, +r: Bool, +w: Bool, +x: M.Piece) ->
    {B.fits(f, r, C.Man{w, M.kind(x)}) == True{} : Bool}:
  match x:
    case M.Queen{}: {==}
    case M.Rook{}: {==}
    case M.Bishop{}: {==}
    case M.Knight{}: {==}

def first(+f: U32, +r: Bool, +p: M.Pairing, +w: Nat) ->
    {B.related(f, r, X.first(away(p, w, r)), X.first(home(p, w))) == True{} : Bool}:
  match r p:
    case False{} M.Together{+a, _}: B.painted(f, r, C.Man{True{}, M.kind(a)}, officer(f, r, True{}, a))
    case False{} M.Apart{+a, _}: B.painted(f, r, C.Man{True{}, M.kind(a)}, officer(f, r, True{}, a))
    case True{} M.Together{+a, _}: B.painted(f, r, C.Man{False{}, M.kind(a)}, officer(f, r, False{}, a))
    case True{} M.Apart{+a, _}: B.painted(f, r, C.Man{False{}, M.kind(a)}, officer(f, r, False{}, a))

def second(+f: U32, +r: Bool, +p: M.Pairing, +w: Nat) ->
    {B.related(f, r, X.second(away(p, w, r)), X.second(home(p, w))) == True{} : Bool}:
  match r p:
    case False{} M.Together{_, +b}: B.painted(f, r, C.Man{True{}, M.kind(b)}, officer(f, r, True{}, b))
    case False{} M.Apart{_, +b}: B.painted(f, r, C.Man{False{}, M.kind(b)}, officer(f, r, False{}, b))
    case True{} M.Together{_, +b}: B.painted(f, r, C.Man{False{}, M.kind(b)}, officer(f, r, False{}, b))
    case True{} M.Apart{_, +b}: B.painted(f, r, C.Man{True{}, M.kind(b)}, officer(f, r, True{}, b))

def equal(+x: M.Piece, +y: M.Piece, yes: {U32.is_eq(M.piece_id(x), M.piece_id(y)) == True{} : Bool}) ->
    {M.kind(x) == M.kind(y) : C.KindOfMan}:
  match x y:
    case M.Queen{} M.Queen{}: {==}
    case M.Queen{} M.Rook{}: Empty.absurd({M.kind(x) == M.kind(y) : C.KindOfMan}, Move.absurd_bool(yes))
    case M.Queen{} M.Bishop{}: Empty.absurd({M.kind(x) == M.kind(y) : C.KindOfMan}, Move.absurd_bool(yes))
    case M.Queen{} M.Knight{}: Empty.absurd({M.kind(x) == M.kind(y) : C.KindOfMan}, Move.absurd_bool(yes))
    case M.Rook{} M.Queen{}: Empty.absurd({M.kind(x) == M.kind(y) : C.KindOfMan}, Move.absurd_bool(yes))
    case M.Rook{} M.Rook{}: {==}
    case M.Rook{} M.Bishop{}: Empty.absurd({M.kind(x) == M.kind(y) : C.KindOfMan}, Move.absurd_bool(yes))
    case M.Rook{} M.Knight{}: Empty.absurd({M.kind(x) == M.kind(y) : C.KindOfMan}, Move.absurd_bool(yes))
    case M.Bishop{} M.Queen{}: Empty.absurd({M.kind(x) == M.kind(y) : C.KindOfMan}, Move.absurd_bool(yes))
    case M.Bishop{} M.Rook{}: Empty.absurd({M.kind(x) == M.kind(y) : C.KindOfMan}, Move.absurd_bool(yes))
    case M.Bishop{} M.Bishop{}: {==}
    case M.Bishop{} M.Knight{}: Empty.absurd({M.kind(x) == M.kind(y) : C.KindOfMan}, Move.absurd_bool(yes))
    case M.Knight{} M.Queen{}: Empty.absurd({M.kind(x) == M.kind(y) : C.KindOfMan}, Move.absurd_bool(yes))
    case M.Knight{} M.Rook{}: Empty.absurd({M.kind(x) == M.kind(y) : C.KindOfMan}, Move.absurd_bool(yes))
    case M.Knight{} M.Bishop{}: Empty.absurd({M.kind(x) == M.kind(y) : C.KindOfMan}, Move.absurd_bool(yes))
    case M.Knight{} M.Knight{}: {==}

def exchange(+p: M.Pairing, +w: Nat, yes: {I.ordered_pair(p) == True{} : Bool}) ->
    {X.first(home(p, w)) == X.second(home(p, w)) : C.Cell}:
  match p:
    case M.Together{+x, +y}:
      Equal.cong(C.KindOfMan, C.Cell, k => C.Man{True{}, k}, M.kind(x), M.kind(y), equal(x, y, yes))
    case M.Apart{_, _}: Empty.absurd({X.first(home(p, w)) == X.second(home(p, w)) : C.Cell}, Move.absurd_bool(yes))

def aligned(f: U32, +s: U32, x: U32) -> Bool:
  (U32.is_lt(s, 64) && U32.is_eq(S.square(f, s), x)) && True{}

def locations(swap: Bool, +f: U32, +k: U32, +j: U32) -> Bool:
  match swap:
    case False{}:
      aligned(f, I.square(k, 13n), I.square(j, 13n)) && aligned(f, I.square(k, 19n), I.square(j, 19n))
    case True{}:
      Bool.not(S.same_index(I.square(j, 13n), I.square(j, 19n))) &&
        (aligned(f, I.square(k, 13n), I.square(j, 19n)) && aligned(f, I.square(k, 19n), I.square(j, 13n)))

def positions(+swap: Bool, +f: U32, +r: Bool, +p: M.Pairing, +w: Nat, +k: U32, +j: U32,
    can: {Bool.not(swap) || I.ordered_pair(p) == True{} : Bool}) ->
    {X.extras_ok(f, r, away(p, w, r), home(p, w), k, j, swap) == locations(swap, f, k, j) : Bool}:
  match swap:
    case False{}:
      +a = U32.is_lt(I.square(k, 13n), 64) && U32.is_eq(S.square(f, I.square(k, 13n)), I.square(j, 13n))
      +b = U32.is_lt(I.square(k, 19n), 64) && U32.is_eq(S.square(f, I.square(k, 19n)), I.square(j, 19n))
      +s = away(p, w, r)
      +t = home(p, w)
      %first(f, r, p, w) : {X.extras_ok(f, r, s, t, k, j, False{}) == (a && _) && (b && True{}) : Bool}
      %second(f, r, p, w) : {X.extras_ok(f, r, s, t, k, j, False{}) == (a && B.related(f, r, X.first(s), X.first(t))) && (b && _) : Bool}
      {==}
    case True{}:
      +a = U32.is_lt(I.square(k, 13n), 64) && U32.is_eq(S.square(f, I.square(k, 13n)), I.square(j, 19n))
      +b = U32.is_lt(I.square(k, 19n), 64) && U32.is_eq(S.square(f, I.square(k, 19n)), I.square(j, 13n))
      +s = away(p, w, r)
      +t = home(p, w)
      +d = Bool.not(S.same_index(I.square(j, 13n), I.square(j, 19n)))
      %first(f, r, p, w) : {X.extras_ok(f, r, s, t, k, j, True{}) == d && ((a && _) && (b && True{})) : Bool}
      %second(f, r, p, w) : {X.extras_ok(f, r, s, t, k, j, True{}) == d && ((a && B.related(f, r, X.first(s), X.first(t))) && (b && _)) : Bool}
      %exchange(p, w, can) :
        {d && ((a && B.related(f, r, X.first(s), _)) && (b && B.related(f, r, X.second(s), X.first(t)))) ==
         d && ((a && B.related(f, r, X.first(s), X.first(t))) && (b && B.related(f, r, X.second(s), _))) : Bool}
      {==}

def occupancy(sorted: Bool, k: U32) -> Bool: I.arranged(sorted, k) && True{}

def compatible(sorted: Bool, +f: U32, +k: U32, +j: U32) -> Bool:
  Bool.not(X.swap(f, k, j)) || sorted

def regular(+sorted: Bool, +f: U32, +r: Bool, +k: U32, +j: U32) -> Bool:
  compatible(sorted, f, k, j) &&
    ((U32.is_lt(f, 8) && S.same(occupancy(sorted, k), occupancy(sorted, j))) &&
      (X.flags(r, k, j) && (X.kings_ok(f, r, k, j) && locations(X.swap(f, k, j), f, k, j))))

def no_rook(+p: M.Pairing, +owner: Bool, +k: U32) -> {I.possible(0, p, owner, k) == True{} : Bool}:
  match p:
    case M.Apart{_, _}: {==}
    case M.Together{_, _}: {==}

def unrestricted(+p: M.Pairing, +owner: Bool, +k: U32, yes: {U32.is_eq(X.rights(k), 0) == True{} : Bool}) ->
    {occupancy(I.ordered_pair(p), k) == I.used(p, k) && I.possible(X.rights(k), p, owner, k) : Bool}:
  %Equal.sym(U32, X.rights(k), 0, Move.eq_u32(X.rights(k), 0, yes)) : {occupancy(I.ordered_pair(p), k) == I.used(p, k) && I.possible(_, p, owner, k) : Bool}
  %Equal.sym(Bool, I.possible(0, p, owner, k), True{}, no_rook(p, owner, k)) :
    {occupancy(I.ordered_pair(p), k) == I.used(p, k) && _ : Bool}
  {==}

def no_rights(+r: Bool, +k: U32, +j: U32, yes: {X.flags(r, k, j) == True{} : Bool}) ->
    {U32.is_eq(X.rights(k), 0) && U32.is_eq(X.rights(j), 0) == True{} : Bool}:
  K.and_left(U32.is_eq(X.rights(k), 0) && U32.is_eq(X.rights(j), 0), S.same(B.color(r, X.turn(k)), X.turn(j)), yes)

def eligible(+f: U32, +r: Bool, +p: M.Pairing, +w: Nat, +a: A.Key, +b: A.Key,
    +yes: {regular(I.ordered_pair(p), f, r, D.raw(away(p, w, r), a), D.raw(home(p, w), b)) == True{} : Bool}) ->
    {X.eligible(f, r, away(p, w, r), home(p, w), a, b) == True{} : Bool}:
  +s = away(p, w, r)
  +t = home(p, w)
  +k = D.raw(s, a)
  +j = D.raw(t, b)
  +sort = I.ordered_pair(p)
  +can = compatible(sort, f, k, j)
  +ok = U32.is_lt(f, 8) && S.same(occupancy(sort, k), occupancy(sort, j))
  +both = X.flags(r, k, j)
  +swap = X.swap(f, k, j)
  +geo = X.kings_ok(f, r, k, j) && locations(swap, f, k, j)
  +all = K.and_right(can, ok && (both && geo), yes)
  +right = K.and_right(ok, both && geo, all)
  +eq = no_rights(r, k, j, K.and_left(both, geo, right))
  +l = U32.is_eq(X.rights(k), 0)
  +h = U32.is_eq(X.rights(j), 0)
  +z = both && X.pieces(f, r, s, t, k, j)
  %unrestricted(p, Bool.not(r), k, K.and_left(l, h, eq)) :
    {(U32.is_lt(f, 8) && S.same(_, D.candidates(t, b))) && z == True{} : Bool}
  %unrestricted(p, True{}, j, K.and_right(l, h, eq)) :
    {(U32.is_lt(f, 8) && S.same(occupancy(sort, k), _)) && z == True{} : Bool}
  %Equal.sym(Bool, X.extras_ok(f, r, s, t, k, j, swap), locations(swap, f, k, j),
      positions(swap, f, r, p, w, k, j, K.and_left(can, ok && (both && geo), yes))) :
    {ok && (both && (X.kings_ok(f, r, k, j) && _)) == True{} : Bool}
  all
