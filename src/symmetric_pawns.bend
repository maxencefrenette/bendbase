import Base
import ../laws/move_rules.bend as C
import ./square_range.bend as R
import ./board_symmetry.bend as S
import ./mapped_board.bend as B
import ./symmetric_attacks.bend as A
import ./pawn_geometry.bend as P
import ./pawn_moves.bend as Move
import ./king_safety.bend as K

def vacant(+f: U32, +r: Bool, +b: C.Board, +c: C.Board, +s: U32, boards: B.Match(f, r, b, c), on: R.inside(s)) ->
    {C.vacant(C.at(b, s)) == C.vacant(C.at(c, S.square(f, s))) : Bool}:
  +x = C.at(b, s)
  +y = C.at(c, S.square(f, s))
  %B.image(f, r, x, y, B.cells(f, r, b, c, s, boards, on)) : {C.vacant(x) == C.vacant(_) : Bool}
  A.vacant(r, x)

def owns(+r: Bool, +w: Bool, +x: C.Cell) ->
    {C.owns(~C.is_pawn, w, x) == C.owns(~C.is_pawn, B.color(r, w), B.paint(r, x)) : Bool}:
  match x:
    case C.Vacant{}: {==}
    case C.Man{+v, +k}:
      Equal.cong(Bool, Bool, z => Bool.not(z) && C.is_pawn(k), Bool.xor(v, w), Bool.xor(B.color(r, v), B.color(r, w)), A.colors(r, v, w))

def neighbor(+f: U32, +r: Bool, +b: C.Board, +c: C.Board, +w: Bool, +s: U32, +t: U32,
             boards: B.Match(f, r, b, c), on: R.inside(s), same: {S.square(f, s) == t : U32}) ->
    {C.owns(~C.is_pawn, Bool.not(w), C.at(b, s)) == C.owns(~C.is_pawn, Bool.not(B.color(r, w)), C.at(c, t)) : Bool}:
  +x = C.at(b, s)
  +y = C.at(c, S.square(f, s))
  +v = B.color(r, Bool.not(w))
  +l = C.owns(~C.is_pawn, Bool.not(w), x)
  %same : {l == C.owns(~C.is_pawn, Bool.not(B.color(r, w)), C.at(c, _)) : Bool}
  %A.opponent(r, w) : {l == C.owns(~C.is_pawn, _, y) : Bool}
  %B.image(f, r, x, y, B.cells(f, r, b, c, s, boards, on)) : {l == C.owns(~C.is_pawn, v, _) : Bool}
  owns(r, Bool.not(w), x)

def push(+w: Bool, +a: U32, +z: U32, b: C.Board) -> Bool:
  C.advance(w, a, z, 1) || (S.start(w, a) && C.advance(w, a, z, 2) && C.clear(b, 0, a, z))

def take(+w: Bool, +a: U32, +z: U32, b: C.Board, ep: U32) -> Bool:
  U32.is_eq(z, ep) && S.fifth(w, a) && C.owns(~C.is_pawn, Bool.not(w), C.at(b, C.beside(a, z)))

def advance(+f: U32, +w: Bool, +a: U32, +z: U32, +v: Bool, +x: U32, +y: U32, +b: C.Board, +c: C.Board,
            p: P.Facts<f, w, a, z, v, x, y>, open: {C.clear(b, 0, a, z) == C.clear(c, 0, x, y) : Bool}) ->
    {push(w, a, z, b) == push(v, x, y, c) : Bool}:
  match p:
    case P.Facts{_, _, _, _, start, _, _, one, two, _}:
      +l = push(w, a, z, b)
      %one : {l == _ || (S.start(v, x) && C.advance(v, x, y, 2) && C.clear(c, 0, x, y)) : Bool}
      %start : {l == C.advance(w, a, z, 1) || (_ && C.advance(v, x, y, 2) && C.clear(c, 0, x, y)) : Bool}
      %two : {l == C.advance(w, a, z, 1) || (S.start(w, a) && _ && C.clear(c, 0, x, y)) : Bool}
      %open : {l == C.advance(w, a, z, 1) || (S.start(w, a) && C.advance(w, a, z, 2) && _) : Bool}
      {==}

def capture(+f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +w: Bool, +a: U32, +z: U32, +ep: U32,
            ok: S.Good(f, g), boards: B.Match(f, r, b, c), iz: R.inside(z),
            p: P.Facts<f, w, a, z, B.color(r, w), S.square(f, a), S.square(f, z)>) ->
    {take(w, a, z, b, ep) == take(B.color(r, w), S.square(f, a), S.square(f, z), c, S.ep(f, ep)) : Bool}:
  match p:
    case P.Facts{_, _, on, beside, _, _, fifth, _, _, _}:
      +x = S.square(f, a)
      +y = S.square(f, z)
      +v = B.color(r, w)
      +other = C.owns(~C.is_pawn, Bool.not(v), C.at(c, C.beside(x, y)))
      +l = take(w, a, z, b, ep)
      %P.target(f, g, z, ep, U32.is_lt(ep, 64), ok, iz, {==}) : {l == _ && S.fifth(v, x) && other : Bool}
      %fifth : {l == U32.is_eq(z, ep) && _ && other : Bool}
      %neighbor(f, r, b, c, w, C.beside(a, z), C.beside(x, y), boards, on, beside) : {l == U32.is_eq(z, ep) && S.fifth(w, a) && _ : Bool}
      {==}

def step(+f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +w: Bool, +a: U32, +z: U32, +ep: U32,
         +ok: S.Good(f, g), +boards: B.Match(f, r, b, c), ia: R.inside(a), +iz: R.inside(z),
         +p: P.Facts<f, w, a, z, B.color(r, w), S.square(f, a), S.square(f, z)>) ->
    {C.pawn_step(b, w, ep, a, z) == C.pawn_step(c, B.color(r, w), S.ep(f, ep), S.square(f, a), S.square(f, z)) : Bool}:
  match p:
    case P.Facts{pawn, line, _, _, _, _, _, _, _, _}:
      +x = S.square(f, a)
      +y = S.square(f, z)
      +v = B.color(r, w)
      +l = C.pawn_step(b, w, ep, a, z)
      +empty = C.vacant(C.at(b, z))
      +right = S.pawn(v, x, y)
      +go = push(v, x, y, c)
      +eat = take(v, x, y, c, S.ep(f, ep))
      %vacant(f, r, b, c, z, boards, iz) : {l == (S.straight(x, y) && _ && go) || (right && (Bool.not(_) || eat)) : Bool}
      %line : {l == (_ && empty && go) || (right && (Bool.not(empty) || eat)) : Bool}
      %pawn : {l == (S.straight(a, z) && empty && go) || (_ && (Bool.not(empty) || eat)) : Bool}
      %advance(f, w, a, z, v, x, y, b, c, p, A.clear(f, g, r, b, c, a, z, ok, boards, ia, iz)) :
        {l == (S.straight(a, z) && empty && _) || (S.pawn(w, a, z) && (Bool.not(empty) || eat)) : Bool}
      %capture(f, g, r, b, c, w, a, z, ep, ok, boards, iz, p) :
        {l == (S.straight(a, z) && empty && push(w, a, z, b)) || (S.pawn(w, a, z) && (Bool.not(empty) || _)) : Bool}
      {==}

def geometry(+f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +w: Bool, +a: U32, +z: U32, +ep: U32, +m: U32,
             +ok: S.Good(f, g), +boards: B.Match(f, r, b, c), ia: R.inside(a), +iz: R.inside(z),
             +p: P.Facts<f, w, a, z, B.color(r, w), S.square(f, a), S.square(f, z)>) ->
    {C.geometry(b, 0, w, ep, a, z, m, C.Pawn{}) == C.geometry(c, 0, B.color(r, w), S.ep(f, ep), S.square(f, a), S.square(f, z), m, C.Pawn{}) : Bool}:
  match p:
    case P.Facts{_, _, _, _, _, last, _, _, _, _}:
      +l = C.geometry(b, 0, w, ep, a, z, m, C.Pawn{})
      +can = Bool.not(Bool.xor(S.last(w, z), U32.is_ne(m, 0))) && U32.is_le(m, 4)
      %step(f, g, r, b, c, w, a, z, ep, ok, boards, ia, iz, p) :
        {l == Bool.not(Bool.xor(S.last(B.color(r, w), S.square(f, z)), U32.is_ne(m, 0))) && U32.is_le(m, 4) && _ : Bool}
      %last : {l == Bool.not(Bool.xor(_, U32.is_ne(m, 0))) && U32.is_le(m, 4) && C.pawn_step(b, w, ep, a, z) : Bool}
      {==}

def fits(+f: U32, +r: Bool, +w: Bool, +k: C.KindOfMan, +tag: Move.Promotion, allowed: {B.fits(f, r, C.Man{w, k}) == True{} : Bool}) ->
    {B.fits(f, r, C.landing(w, k, Move.code(tag))) == True{} : Bool}:
  match tag:
    case Move.Ordinary{}: allowed
    case Move.Knight{}: {==}
    case Move.Bishop{}: {==}
    case Move.Rook{}: {==}
    case Move.Queen{}: {==}

def landing(+r: Bool, +w: Bool, +k: C.KindOfMan, +tag: Move.Promotion) ->
    {B.paint(r, C.landing(w, k, Move.code(tag))) == C.landing(B.color(r, w), k, Move.code(tag)) : C.Cell}:
  match tag:
    case Move.Ordinary{}: {==}
    case Move.Knight{}: {==}
    case Move.Bishop{}: {==}
    case Move.Rook{}: {==}
    case Move.Queen{}: {==}

def moved(+b: C.Board, +w: Bool, +k: C.KindOfMan, +a: U32, +z: U32, m: U32) -> C.Board:
  C.put(C.put(b, a, C.Vacant{}), z, C.landing(w, k, m))

def placed(+f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +w: Bool, +k: C.KindOfMan, +a: U32, +z: U32, +tag: Move.Promotion,
           +ok: S.Good(f, g), boards: B.Match(f, r, b, c), ia: R.inside(a), iz: R.inside(z), allowed: {B.fits(f, r, C.Man{w, k}) == True{} : Bool}) ->
    B.Match(f, r, moved(b, w, k, a, z, Move.code(tag)), moved(c, B.color(r, w), k, S.square(f, a), S.square(f, z), Move.code(tag))):
  +m = Move.code(tag)
  +x = S.square(f, a)
  +y = S.square(f, z)
  +l = C.put(b, a, C.Vacant{})
  +q = C.put(c, x, C.Vacant{})
  lift = B.put(f, g, r, b, c, a, C.Vacant{}, ok, boards, ia, {==})
  fit = fits(f, r, w, k, tag, allowed)
  %landing(r, w, k, tag) : B.Match(f, r, moved(b, w, k, a, z, m), C.put(q, y, _))
  B.put(f, g, r, l, q, z, C.landing(w, k, m), ok, lift, iz, fit)

def remove(+on: Bool, +f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +w: Bool, +a: U32, +z: U32,
           ok: S.Good(f, g), boards: B.Match(f, r, b, c), inside: R.inside(C.beside(a, z)),
           beside: {S.square(f, C.beside(a, z)) == C.beside(S.square(f, a), S.square(f, z)) : U32}) ->
    B.Match(f, r, C.special_squares(b, w, a, z, False{}, on), C.special_squares(c, B.color(r, w), S.square(f, a), S.square(f, z), False{}, on)):
  match on:
    case False{}: boards
    case True{}:
      %beside : B.Match(f, r, C.put(b, C.beside(a, z), C.Vacant{}), C.put(c, _, C.Vacant{}))
      B.put(f, g, r, b, c, C.beside(a, z), C.Vacant{}, ok, boards, inside, {==})

def after(+f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +w: Bool, +a: U32, +z: U32, +m: U32,
          ok: S.Good(f, g), boards: B.Match(f, r, b, c), iz: R.inside(z),
          p: P.Facts<f, w, a, z, B.color(r, w), S.square(f, a), S.square(f, z)>,
          put: B.Match(f, r, moved(b, w, C.Pawn{}, a, z, m), moved(c, B.color(r, w), C.Pawn{}, S.square(f, a), S.square(f, z), m))) ->
    B.Match(f, r, C.after_piece(b, w, C.Pawn{}, a, z, m), C.after_piece(c, B.color(r, w), C.Pawn{}, S.square(f, a), S.square(f, z), m)):
  match p:
    case P.Facts{_, line, inside, beside, _, _, _, _, _, _}:
      +x = S.square(f, a)
      +y = S.square(f, z)
      +v = B.color(r, w)
      +l = moved(b, w, C.Pawn{}, a, z, m)
      +q = moved(c, v, C.Pawn{}, x, y, m)
      +yes = Bool.not(S.straight(a, z)) && C.vacant(C.at(b, z))
      +left = C.special_squares(l, w, a, z, False{}, yes)
      %line : B.Match(f, r, left, C.special_squares(q, v, x, y, False{}, Bool.not(_) && C.vacant(C.at(c, y))))
      %vacant(f, r, b, c, z, boards, iz) : B.Match(f, r, left, C.special_squares(q, v, x, y, False{}, Bool.not(S.straight(a, z)) && _))
      remove(yes, f, g, r, l, q, w, a, z, ok, put, inside, beside)

def next_ep(+w: Bool, +k: C.KindOfMan, +a: U32, +z: U32) -> U32:
  C.choose(C.is_pawn(k) && C.advance(w, a, z, 2), U32.div(U32.add(a, z), 2), 64)

def double(+f: U32, +g: U32, +r: Bool, +b: C.Board, +w: Bool, +ep: U32, +a: U32, +z: U32, +m: U32, +k: C.KindOfMan,
           ok: S.Good(f, g), ia: R.inside(a), iz: R.inside(z), allowed: {B.fits(f, r, C.Man{w, k}) == True{} : Bool},
           legal: {C.geometry(b, 0, w, ep, a, z, m, k) == True{} : Bool}) ->
    {S.ep(f, next_ep(w, k, a, z)) == next_ep(B.color(r, w), k, S.square(f, a), S.square(f, z)) : U32}:
  match k:
    case C.Pawn{}:
      +can = Bool.not(Bool.xor(S.last(w, z), U32.is_ne(m, 0))) && U32.is_le(m, 4)
      step = K.and_right(can, C.pawn_step(b, w, ep, a, z), legal)
      P.skipped(f, w, a, z, B.color(r, w), S.square(f, a), S.square(f, z), P.facts(f, g, r, w, a, z, ok, ia, iz, allowed), P.path(b, w, ep, a, z, step))
    case C.King{}: {==}
    case C.Knight{}: {==}
    case C.Bishop{}: {==}
    case C.Rook{}: {==}
    case C.Queen{}: {==}
