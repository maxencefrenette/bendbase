import Base
import ./mapped_placement.bend as Placed
import ./board_symmetry.bend as S
import ./square_range.bend as R
import ./king_safety.bend as K
import ./kvk_move.bend as Move
import ./four_man_symmetry.bend as X
import ./four_man_index.bend as I
import ./four_man_material.bend as M
import ./pawn_index.bend as P
import ./color_reflection.bend as Flip
import ./pawn_symmetry.bend as Match
import ./pawn_sparse_index.bend as Z
import ./table_layout.bend as Plane
import ./mapped_board.bend as B
import ./table_address.bend as A

# A pawn and one mobile officer use the same address transformation
# on every ordinary plane. Check the turn, kings and officer once for
# each address. The plane then only has to check its fixed pawn and
# the two piece colors. Occupancy of the pawn square is preserved by
# the injectivity of the board transformation.
def white(k: U32) -> U32: I.square(k, 1n)
def black(k: U32) -> U32: I.square(k, 7n)
def extra(k: U32) -> U32: I.square(k, 13n)
def separate(+k: U32) -> Bool: U32.is_ne(white(k), black(k))

def maps(+f: U32, +a: U32, b: U32) -> Bool:
  U32.is_lt(a, 64) && U32.is_eq(S.square(f, a), b)

def turn(r: Bool, k: U32, j: U32) -> Bool:
  S.same(B.color(r, X.turn(k)), X.turn(j))

def clear(+k: U32) -> Bool: P.clear_of_kings(extra(k), k)

def inspect(on: Bool, +f: U32, +r: Bool, +k: U32, +j: U32) -> Bool:
  match on:
    case False{}: Bool.not(separate(j))
    case True{}:
      (separate(j) && S.same(clear(k), clear(j))) &&
        (turn(r, k, j) && (X.kings_ok(f, r, k, j) && maps(f, extra(k), extra(j))))

def orient(file: Bool, color: Bool, k: U32) -> U32:
  match file color:
    case False{} False{}: k
    case False{} True{}: Flip.mobile(k)
    case True{} False{}: U32.xor(k, 58254)
    case True{} True{}: U32.xor(Flip.mobile(k), 58254)

def check(+f: U32, +r: Bool, n: Nat, +bit: A.Key, +k: A.Key) -> Bool:
  match n:
    case 0n:
      +a = A.low(k)
      inspect(separate(a), f, r, a, orient(S.bit(f, 1), r, a))
    case 1n++j:
      +next = A.double(bit)
      l h = check(f, r, j, next, k) check(f, r, j, next, A.combine(k, bit))
      l && h

def applies(+f: U32, +r: Bool, +s: P.Layout, +t: P.Layout) -> Bool:
  match s t:
    case P.WithPiece{+w, a, v, x} P.WithPiece{+b, d, u, y}:
      (Bool.not(P.wing(s)) && Bool.not(P.mirrored(s))) &&
        ((S.same(P.wing(t), S.bit(f, 1)) && S.same(P.mirrored(t), r)) &&
          (Placed.aligned(f, r, a, d, Match.pawn(w), Match.pawn(b)) &&
            B.related(f, r, Match.officer(v, x), Match.officer(u, y))))
    case _ _: False{}

def unchanged(+f: U32, +a: U32, +b: U32, +x: U32, +y: U32, ok: S.Good(f, S.inverse(f)),
              +p: {maps(f, a, x) == True{} : Bool}, +q: {maps(f, b, y) == True{} : Bool}) ->
    {U32.is_ne(a, b) == U32.is_ne(x, y) : Bool}:
  +i = U32.is_lt(a, 64)
  +j = U32.is_lt(b, 64)
  +u = U32.is_eq(S.square(f, a), x)
  +v = U32.is_eq(S.square(f, b), y)
  %Move.eq_u32(S.square(f, a), x, K.and_right(i, u, p)) : {U32.is_ne(a, b) == U32.is_ne(_, y) : Bool}
  %Move.eq_u32(S.square(f, b), y, K.and_right(j, v, q)) : {U32.is_ne(a, b) == U32.is_ne(S.square(f, a), _) : Bool}
  Equal.cong(Bool, Bool, e => Bool.not(e), U32.is_eq(a, b), U32.is_eq(S.square(f, a), S.square(f, b)),
    S.equal_square(f, S.inverse(f), a, b, ok, K.and_left(i, u, p), K.and_left(j, v, q)))

def swap(+x: Bool, +y: Bool) -> {x && y == y && x : Bool}:
  match x y:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def pair(+f: U32, +r: Bool, +a: U32, +b: U32, +k: U32, +x: U32, +y: U32, +ok: S.Good(f, S.inverse(f)),
         +p: {maps(f, a, b) == True{} : Bool},
         +both: {Placed.two(f, r, white(k), black(k), x, y, Placed.king(True{}), Placed.king(False{}), Placed.king(Bool.not(r)), Placed.king(r)) == True{} : Bool}) ->
    {P.clear_of_kings(a, k) == U32.is_ne(b, x) && U32.is_ne(b, y) : Bool}:
  +l = maps(f, white(k), x)
  +h = maps(f, black(k), y)
  +c = B.related(f, r, Placed.king(True{}), Placed.king(Bool.not(r)))
  +d = B.related(f, r, Placed.king(False{}), Placed.king(r))
  +one = K.and_left(l, c, K.and_left(l && c, h && d, both))
  +two = K.and_left(h, d, K.and_right(l && c, h && d, both))
  %unchanged(f, a, white(k), b, x, ok, p, one) : {P.clear_of_kings(a, k) == _ && U32.is_ne(b, y) : Bool}
  %unchanged(f, a, black(k), b, y, ok, p, two) : {P.clear_of_kings(a, k) == U32.is_ne(a, white(k)) && _ : Bool}
  {==}

def kings(+f: U32, +r: Bool, +a: U32, +b: U32, +k: U32, +j: U32, ok: S.Good(f, S.inverse(f)),
          p: {maps(f, a, b) == True{} : Bool}, yes: {X.kings_ok(f, r, k, j) == True{} : Bool}) ->
    {P.clear_of_kings(a, k) == P.clear_of_kings(b, j) : Bool}:
  match r:
    case False{}: pair(f, r, a, b, k, white(j), black(j), ok, p, yes)
    case True{}:
      +d = Bool.not(S.same_index(white(j), black(j)))
      +e = Placed.two(f, r, white(k), black(k), black(j), white(j), Placed.king(True{}), Placed.king(False{}), Placed.king(False{}), Placed.king(True{}))
      %swap(U32.is_ne(b, black(j)), U32.is_ne(b, white(j))) : {P.clear_of_kings(a, k) == _ : Bool}
      pair(f, r, a, b, k, black(j), white(j), ok, p, K.and_right(d, e, yes))


def free(+on: Bool, +a: U32, +k: U32) -> Bool:
  on && P.clear_of_kings(a, k) && clear(k) && U32.is_ne(a, extra(k))

def reflexive(+x: Bool) -> {S.same(x, x) == True{} : Bool}:
  match x:
    case False{}: {==}
    case True{}: {==}

def distinct(+f: U32, +r: Bool, +a: U32, +b: U32, +k: U32, +j: U32, +ok: S.Good(f, S.inverse(f)),
             +p: {maps(f, a, b) == True{} : Bool}, +q: {maps(f, extra(k), extra(j)) == True{} : Bool},
             same: {separate(k) == separate(j) : Bool}, officer: {S.same(clear(k), clear(j)) == True{} : Bool},
             yes: {X.kings_ok(f, r, k, j) == True{} : Bool}) ->
    {S.same(free(separate(k), a, k), free(separate(j), b, j)) == True{} : Bool}:
  +x = free(separate(k), a, k)
  +y = P.clear_of_kings(b, j)
  +z = U32.is_ne(b, extra(j))
  %same : {S.same(x, _ && y && clear(j) && z) == True{} : Bool}
  %kings(f, r, a, b, k, j, ok, p, yes) : {S.same(x, separate(k) && _ && clear(j) && z) == True{} : Bool}
  %S.agree(clear(k), clear(j), officer) : {S.same(x, separate(k) && P.clear_of_kings(a, k) && _ && z) == True{} : Bool}
  %unchanged(f, a, extra(k), b, extra(j), ok, p, q) :
    {S.same(x, separate(k) && P.clear_of_kings(a, k) && clear(k) && _) == True{} : Bool}
  reflexive(x)

def Evidence(+on: Bool, +l: Bool, +h: Bool) -> Data:
  Either<&2, &2, {on == True{} : Bool}, Sigma<&2, &2, {l == False{} : Bool}, _ => {h == False{} : Bool}>>

def matched(+f: U32, +r: Bool, +s: P.Layout, +t: P.Layout, +k: U32, +j: U32) -> Bool:
  (turn(r, k, j) && S.same(P.distinct(s, k), P.distinct(t, j))) && Match.pieces(f, r, s, t, k, j)

def decision(+f: U32, +r: Bool, +w: Bool, +a: U32, +v: Bool, +x: M.Piece, +b: Bool, +d: U32, +u: Bool, +y: M.Piece,
             +k: U32, +j: U32, +on: Bool, +ok: S.Good(f, S.inverse(f)), eq: {separate(k) == on : Bool},
             +layout: {Placed.aligned(f, r, a, d, Match.pawn(w), Match.pawn(b)) &&
               B.related(f, r, Match.officer(v, x), Match.officer(u, y)) == True{} : Bool},
             +yes: {inspect(on, f, r, k, j) == True{} : Bool}) ->
    Evidence(matched(f, r, P.WithPiece{w, a, v, x}, P.WithPiece{b, d, u, y}, k, j),
      free(separate(k), a, k) && True{}, free(separate(j), d, j) && True{}):
  match on:
    case False{}:
      Inr{(Equal.cong(Bool, Bool, e => free(e, a, k) && True{}, separate(k), False{}, eq),
        Equal.cong(Bool, Bool, e => free(e, d, j) && True{}, separate(j), False{}, K.not_true(separate(j), yes)))}
    case True{}:
      +piece = B.related(f, r, Match.officer(v, x), Match.officer(u, y))
      +pawn = Placed.aligned(f, r, a, d, Match.pawn(w), Match.pawn(b))
      +p = K.and_left(pawn, piece, layout)
      +q = K.and_right(pawn, piece, layout)
      +side = turn(r, k, j)
      +diff = S.same(clear(k), clear(j))
      +royal = X.kings_ok(f, r, k, j)
      +mobile = maps(f, extra(k), extra(j))
      +l = K.and_left(separate(j) && diff, side && (royal && mobile), yes)
      +h = K.and_right(separate(j) && diff, side && (royal && mobile), yes)
      +pieces = K.and_right(side, royal && mobile, h)
      +pair_ok = K.and_left(royal, mobile, pieces)
      +moves = K.and_right(royal, mobile, pieces)
      +same = Equal.trans(Bool, separate(k), True{}, separate(j), eq, Equal.sym(Bool, separate(j), True{}, K.and_left(separate(j), diff, l)))
      +pa = K.and_left(maps(f, a, d), B.related(f, r, Match.pawn(w), Match.pawn(b)), p)
      +legal = S.same(free(separate(k), a, k), free(separate(j), d, j))
      legal_ok = distinct(f, r, a, d, k, j, ok, pa, moves, same, K.and_right(separate(j), diff, l), pair_ok)
      +extras = pawn && (mobile && piece)
      occupied = R.holds(pawn, mobile && piece, p, R.holds(mobile, piece, moves, q))
      Inl{R.holds(side && legal, royal && extras, R.holds(side, legal, K.and_left(side, royal && mobile, h), legal_ok),
        R.holds(royal, extras, pair_ok, occupied))}


def oriented(+w: Bool, +a: U32, +v: Bool, +x: M.Piece, +k: U32, +file: Bool, +color: Bool) ->
    {P.by_file(file && U32.is_eq(0, 0), P.WithPiece{w, a, v, x}, P.by_color(color, P.WithPiece{w, a, v, x}, k)) ==
      orient(file, color, k) : U32}:
  match file color:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def address(+w: Bool, +a: U32, +v: Bool, +x: M.Piece, +key: A.Key, +file: Bool, +color: Bool,
            left: {P.wing(P.WithPiece{w, a, v, x}) == file : Bool}, side: {P.mirrored(P.WithPiece{w, a, v, x}) == color : Bool}) ->
    {Match.mobile(False{}, P.WithPiece{w, a, v, x}, key) == orient(file, color, A.low(key)) : U32}:
  +s = {P.WithPiece{w, a, v, x} : P.Layout}
  +k = A.low(key)
  %left : {Match.mobile(False{}, s, key) == orient(_, color, k) : U32}
  %side : {Match.mobile(False{}, s, key) == orient(P.wing(s), _, k) : U32}
  oriented(w, a, v, x, k, P.wing(s), P.mirrored(s))

def no_rights(+r: Bool) -> {P.orient_rights(r, 0) == 0 : U32}:
  match r:
    case False{}: {==}
    case True{}: {==}

def Claim(+f: U32, +r: Bool, +s: P.Layout, +t: P.Layout, +k: U32, +j: U32, +l: U32, +h: U32) -> Data:
  Evidence(((U32.is_eq(l, 0) && U32.is_eq(h, 0)) && (turn(r, k, j) && S.same(P.distinct(s, k), P.distinct(t, j)))) &&
    Match.pieces(f, r, s, t, k, j),
    P.distinct(s, k) && Plane.flags(Plane.FixedPawns{s}, l, k),
    P.distinct(t, j) && Plane.flags(Plane.FixedPawns{t}, h, j))

def Correct(+f: U32, +r: Bool, +s: P.Layout, +t: P.Layout, +key: A.Key) -> Data:
  Evidence(Match.eligible(f, r, False{}, s, t, key),
    Plane.candidate(Z.layout(False{}, s), key), Plane.candidate(Z.layout(False{}, t), key))

def transport(+f: U32, +r: Bool, +s: P.Layout, +t: P.Layout, +key: A.Key,
         left: {Match.mobile(False{}, s, key) == A.low(key) : U32},
         right: {Match.mobile(False{}, t, key) == orient(S.bit(f, 1), r, A.low(key)) : U32},
         proof: Claim(f, r, s, t, A.low(key), orient(S.bit(f, 1), r, A.low(key)), 0, 0)) ->
    Correct(f, r, s, t, key):
  +k = Match.mobile(False{}, s, key)
  +j = Match.mobile(False{}, t, key)
  +l = P.orient_rights(P.mirrored(s), 0)
  +h = P.orient_rights(P.mirrored(t), 0)
  +a = A.low(key)
  +b = orient(S.bit(f, 1), r, a)
  %Equal.sym(U32, l, 0, no_rights(P.mirrored(s))) : Claim(f, r, s, t, k, j, _, h)
  %Equal.sym(U32, h, 0, no_rights(P.mirrored(t))) : Claim(f, r, s, t, k, j, 0, _)
  %Equal.sym(U32, k, a, left) : Claim(f, r, s, t, _, j, 0, 0)
  %Equal.sym(U32, j, b, right) : Claim(f, r, s, t, a, _, 0, 0)
  proof

def entry(+f: U32, +r: Bool, +s: P.Layout, +t: P.Layout, +key: A.Key, ok: S.Good(f, S.inverse(f)),
          +allowed: {applies(f, r, s, t) == True{} : Bool}, yes: {check(f, r, 0n, A.one(), key) == True{} : Bool}) ->
    Correct(f, r, s, t, key):
  match s t:
    case P.WithPiece{+w, +a, +v, +x} P.WithPiece{+b, +d, +u, +y}:
      +home = Bool.not(P.wing(s)) && Bool.not(P.mirrored(s))
      +file = S.same(P.wing(t), S.bit(f, 1))
      +color = S.same(P.mirrored(t), r)
      +layout = Placed.aligned(f, r, a, d, Match.pawn(w), Match.pawn(b)) && B.related(f, r, Match.officer(v, x), Match.officer(u, y))
      +base = K.and_left(home, (file && color) && layout, allowed)
      +away = K.and_right(home, (file && color) && layout, allowed)
      +goal = K.and_left(file && color, layout, away)
      +source_file = K.not_true(P.wing(s), K.and_left(Bool.not(P.wing(s)), Bool.not(P.mirrored(s)), base))
      +source_color = K.not_true(P.mirrored(s), K.and_right(Bool.not(P.wing(s)), Bool.not(P.mirrored(s)), base))
      +tf = S.agree(P.wing(t), S.bit(f, 1), K.and_left(file, color, goal))
      +tc = S.agree(P.mirrored(t), r, K.and_right(file, color, goal))
      +k = A.low(key)
      +j = orient(S.bit(f, 1), r, k)
      transport(f, r, s, t, key, address(w, a, v, x, key, False{}, False{}, source_file, source_color),
        address(b, d, u, y, key, S.bit(f, 1), r, tf, tc),
        decision(f, r, w, a, v, x, b, d, u, y, k, j, separate(k), ok, {==}, K.and_right(file && color, layout, away), yes))
    case P.Solo{_, _} _: Empty.absurd(Correct(f, r, s, t, key), Move.absurd_bool(allowed))
    case P.WithPawn{_, _, _, _} _: Empty.absurd(Correct(f, r, s, t, key), Move.absurd_bool(allowed))
    case P.WithPiece{_, _, _, _} P.Solo{_, _}: Empty.absurd(Correct(f, r, s, t, key), Move.absurd_bool(allowed))
    case P.WithPiece{_, _, _, _} P.WithPawn{_, _, _, _}: Empty.absurd(Correct(f, r, s, t, key), Move.absurd_bool(allowed))

# Only eight low-bit prefixes can carry castling rights. Stop visiting
# profiles as soon as a fixed address bit rules all of them out. If the
# test is conservative, more vertices are checked directly. A premature
# cut still has to pass the symmetry check for the entire subtree.
# Bits 1..12 encode both kings, independent of turn. Reserved slots
# put the same marker (1, 2, 4 or 8) in both six-bit fields.
def unused(bit: A.Key, k: A.Key) -> Bool:
  +mask = U32.and(U32.sub(A.low(bit), 1), 8190)
  +v = U32.and(A.low(k), mask)
  (U32.is_ne(v, U32.and(130, mask)) && U32.is_ne(v, U32.and(260, mask))) &&
    (U32.is_ne(v, U32.and(520, mask)) && U32.is_ne(v, U32.and(1040, mask)))

# Castling uses equal king fields as an escape code. Certify the cuts
# once with the actual decoder. Between cuts the patch still checks
# every vertex and therefore sees all changes to castling rights.
def spare(n: Nat, +bit: A.Key, +k: A.Key) -> Bool:
  match n:
    case 0n: U32.is_eq(P.reserved(A.low(k)), 0)
    case 1n++j:
      +next = A.double(bit)
      l h = spare(j, next, k) spare(j, next, A.combine(k, bit))
      l && h

def cuts(n: Nat, untouched: Bool, +bit: A.Key, +k: A.Key) -> Bool:
  match n untouched:
    case d True{}: spare(d, bit, k)
    case 0n False{}: True{}
    case 1n++j False{}:
      +next = A.double(bit)
      +other = A.combine(k, bit)
      l h = cuts(j, unused(next, k), next, k) cuts(j, unused(next, other), next, other)
      l && h

def safe(n: Nat) -> Bool: cuts(n, False{}, A.one(), A.zero())

def rook(s: P.Layout) -> Bool:
  match s:
    case P.WithPiece{_, _, _, M.Rook{}}: True{}
    case _: False{}

def Plain(+s: P.Layout, +key: A.Key) -> Data:
  Sigma<&2, &2, {Match.mobile(True{}, s, key) == Match.mobile(False{}, s, key) : U32},
    _ => {Plane.rights(Z.layout(True{}, s), key) == Plane.rights(Z.layout(False{}, s), key) : U32}>

def plain(+s: P.Layout, +key: A.Key, yes: {rook(s) == True{} : Bool}, +zero: {P.reserved(A.low(key)) == 0 : U32}) ->
    Plain(s, key):
  match s:
    case P.WithPiece{_, _, _, M.Rook{}}:
      +k = A.low(key)
      +r = P.reserved(k)
      +flip = P.mirrored(s)
      (Equal.cong(U32, U32, d => P.orient_mobile(flip, s, P.restore(k, d), d), r, 0, zero),
       Equal.cong(U32, U32, d => P.orient_rights(flip, d), r, 0, zero))
    case P.WithPiece{_, _, _, M.Knight{}}: Empty.absurd(Plain(s, key), Move.absurd_bool(yes))
    case P.WithPiece{_, _, _, M.Bishop{}}: Empty.absurd(Plain(s, key), Move.absurd_bool(yes))
    case P.WithPiece{_, _, _, M.Queen{}}: Empty.absurd(Plain(s, key), Move.absurd_bool(yes))
    case P.Solo{_, _}: Empty.absurd(Plain(s, key), Move.absurd_bool(yes))
    case P.WithPawn{_, _, _, _}: Empty.absurd(Plain(s, key), Move.absurd_bool(yes))

def convert(+f: U32, +r: Bool, +s: P.Layout, +t: P.Layout, +key: A.Key, l: Plain(s, key), h: Plain(t, key), ok: Correct(f, r, s, t, key)) ->
    Evidence(Match.eligible(f, r, True{}, s, t, key),
      Plane.candidate(Z.layout(True{}, s), key), Plane.candidate(Z.layout(True{}, t), key)):
  (first, left) = l
  (second, right) = h
  +k = Match.mobile(True{}, s, key)
  +j = Match.mobile(True{}, t, key)
  +a = Match.mobile(False{}, s, key)
  +b = Match.mobile(False{}, t, key)
  +x = Plane.rights(Z.layout(True{}, s), key)
  +y = Plane.rights(Z.layout(True{}, t), key)
  +z = Plane.rights(Z.layout(False{}, s), key)
  +u = Plane.rights(Z.layout(False{}, t), key)
  %Equal.sym(U32, k, a, first) : Claim(f, r, s, t, _, j, x, y)
  %Equal.sym(U32, j, b, second) : Claim(f, r, s, t, a, _, x, y)
  %Equal.sym(U32, x, z, left) : Claim(f, r, s, t, a, b, _, y)
  %Equal.sym(U32, y, u, right) : Claim(f, r, s, t, a, b, z, _)
  ok

def regular(+f: U32, +r: Bool, +s: P.Layout, +t: P.Layout, +key: A.Key,
            +rooks: {rook(s) && rook(t) == True{} : Bool},
            clear: {U32.is_eq(P.reserved(A.low(key)), 0) == True{} : Bool}, ok: Correct(f, r, s, t, key)) ->
    Evidence(Match.eligible(f, r, True{}, s, t, key),
      Plane.candidate(Z.layout(True{}, s), key), Plane.candidate(Z.layout(True{}, t), key)):
  +zero = Move.eq_u32(P.reserved(A.low(key)), 0, clear)
  convert(f, r, s, t, key, plain(s, key, K.and_left(rook(s), rook(t), rooks), zero),
    plain(t, key, K.and_right(rook(s), rook(t), rooks), zero), ok)

def group(f: U32, r: Bool, n: Nat) -> Bool: check(f, r, n, A.one(), A.zero())

def prepare(+n: Nat) -> Bool:
  a b = group(2, True{}, n) safe(n)
  l h = group(1, False{}, n) group(3, True{}, n)
  (a && b) && (l && h)

def Certified(+f: U32, +r: Bool) -> Data:
  Sigma<&2, &2, S.Good(f, S.inverse(f)), _ => Sigma<&2, &2, Nat, n =>
    Sigma<&2, &2, {n == 19n : Nat}, _ => Sigma<&2, &2, {group(f, r, n) == True{} : Bool}, _ => {safe(n) == True{} : Bool}>>>>

def size(+n: Nat, eq: {n == 64n : Nat}) -> {Nat.min(n, 19n) == 19n : Nat}:
  %Equal.sym(Nat, n, 64n, eq) : {Nat.min(_, 19n) == 19n : Nat}
  {==}
