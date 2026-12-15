import Base
import ../laws/laws.bend as L
import ../laws/move_rules.bend as C
import ./square_range.bend as R
import ./board_symmetry.bend as S
import ./mapped_board.bend as B
import ./symmetric_attacks.bend as A
import ./symmetric_pawns.bend as Pawn
import ./pawn_geometry.bend as Geo
import ./pawn_moves.bend as Move
import ./move_exact.bend as E
import ./king_safety.bend as K
import ./kvk_move.bend as M

def zero_word(+n: Nat, +w: Word(n)) -> {Word.and(n, Word.zero(n), w) == Word.zero(n) : Word(n)}:
  match n:
    case 0n: {==}
    case 1n++j:
      match w:
        case WCon{_, +t}: Equal.cong(Word(j), Word(1n+j), p => WCon{False{}, p}, Word.and(j, Word.zero(j), t), Word.zero(j), zero_word(j, t))

def zero(+x: U32) -> {U32.and(0, x) == 0 : U32}:
  match x:
    case U32{+w}: Equal.cong(Word(32n), U32, v => U32{v}, Word.and(32n, Word.zero(32n), w), Word.zero(32n), zero_word(32n, w))

def disabled(+x: Bool, +y: Bool, +z: Bool, +s: Bool, +t: Bool) -> {x && False{} && y && z && s && t == False{} : Bool}:
  match x:
    case False{}: {==}
    case True{}: {==}

def no_castle(+b: C.Board, +w: Bool, +a: U32, +z: U32) -> {C.castle(b, 0, w, a, z) == False{} : Bool}:
  +s = C.castle_rook(a, z)
  +king = U32.is_eq(a, C.choose(w, 4, 60)) && U32.is_eq(C.rank(a), C.rank(z)) && U32.is_eq(C.delta(C.file(a), C.file(z)), 2)
  +rook = C.owns(~C.is_rook, w, C.at(b, s))
  +home = Bool.not(C.attacked(b, 64n, Bool.not(w), a))
  +transit = Bool.not(C.attacked(b, 64n, Bool.not(w), U32.div(U32.add(a, z), 2)))
  %Equal.sym(U32, U32.and(0, C.rook_bit(s)), 0, zero(C.rook_bit(s))) :
    {king && U32.is_ne(_, 0) && rook && C.clear(b, 0, a, s) && home && transit == False{} : Bool}
  disabled(king, rook, C.clear(b, 0, a, s), home, transit)

def or_false(+x: Bool) -> {x || False{} == x : Bool}:
  match x:
    case True{}: {==}
    case False{}: {==}

def king(+b: C.Board, +w: Bool, +ep: U32, +a: U32, +z: U32, +m: U32) ->
    {C.geometry(b, 0, w, ep, a, z, m, C.King{}) == U32.is_eq(m, 0) && S.king(a, z) : Bool}:
  +t = S.king(a, z)
  %Equal.sym(Bool, C.castle(b, 0, w, a, z), False{}, no_castle(b, w, a, z)) : {U32.is_eq(m, 0) && (t || _) == U32.is_eq(m, 0) && t : Bool}
  Equal.cong(Bool, Bool, v => U32.is_eq(m, 0) && v, t || False{}, t, or_false(t))

def geometry(+f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +w: Bool, +ep: U32, +a: U32, +z: U32, +m: U32, +k: C.KindOfMan,
             +ok: S.Good(f, g), +boards: B.Match(f, r, b, c), +ia: R.inside(a), +iz: R.inside(z), yes: {B.fits(f, r, C.Man{w, k}) == True{} : Bool}) ->
    {C.geometry(b, 0, w, ep, a, z, m, k) == C.geometry(c, 0, B.color(r, w), S.ep(f, ep), S.square(f, a), S.square(f, z), m, k) : Bool}:
  match k:
    case C.Pawn{}: Pawn.geometry(f, g, r, b, c, w, a, z, ep, m, ok, boards, ia, iz, Geo.facts(f, g, r, w, a, z, ok, ia, iz, yes))
    case C.King{}:
      +x = S.square(f, a)
      +y = S.square(f, z)
      +v = B.color(r, w)
      +test = U32.is_eq(m, 0)
      %Equal.sym(Bool, C.geometry(b, 0, w, ep, a, z, m, k), test && S.king(a, z), king(b, w, ep, a, z, m)) :
        {_ == C.geometry(c, 0, v, S.ep(f, ep), x, y, m, k) : Bool}
      %Equal.sym(Bool, C.geometry(c, 0, v, S.ep(f, ep), x, y, m, k), test && S.king(x, y), king(c, v, S.ep(f, ep), x, y, m)) :
        {test && S.king(a, z) == _ : Bool}
      Equal.cong(Bool, Bool, t => test && t, S.king(a, z), S.king(x, y), A.officer(f, g, r, b, c, w, k, a, z, ok, boards, ia, iz, {==}))
    case C.Queen{}:
      Equal.cong(Bool, Bool, v => U32.is_eq(m, 0) && v, C.attacks_from(b, w, k, a, z), C.attacks_from(c, B.color(r, w), k, S.square(f, a), S.square(f, z)), A.officer(f, g, r, b, c, w, k, a, z, ok, boards, ia, iz, {==}))
    case C.Rook{}:
      Equal.cong(Bool, Bool, v => U32.is_eq(m, 0) && v, C.attacks_from(b, w, k, a, z), C.attacks_from(c, B.color(r, w), k, S.square(f, a), S.square(f, z)), A.officer(f, g, r, b, c, w, k, a, z, ok, boards, ia, iz, {==}))
    case C.Bishop{}:
      Equal.cong(Bool, Bool, v => U32.is_eq(m, 0) && v, C.attacks_from(b, w, k, a, z), C.attacks_from(c, B.color(r, w), k, S.square(f, a), S.square(f, z)), A.officer(f, g, r, b, c, w, k, a, z, ok, boards, ia, iz, {==}))
    case C.Knight{}:
      Equal.cong(Bool, Bool, v => U32.is_eq(m, 0) && v, C.attacks_from(b, w, k, a, z), C.attacks_from(c, B.color(r, w), k, S.square(f, a), S.square(f, z)), A.officer(f, g, r, b, c, w, k, a, z, ok, boards, ia, iz, {==}))

def normal(+b: C.Board, +w: Bool, +ep: U32, +a: U32, +z: U32, +m: U32,
           legal: {C.geometry(b, 0, w, ep, a, z, m, C.King{}) == True{} : Bool}) ->
    {C.after_piece(b, w, C.King{}, a, z, m) == Pawn.moved(b, w, C.King{}, a, z, m) : C.Board}:
  +step = U32.is_eq(m, 0) && S.king(a, z)
  yes = Equal.trans(Bool, step, C.geometry(b, 0, w, ep, a, z, m, C.King{}), True{},
    Equal.sym(Bool, C.geometry(b, 0, w, ep, a, z, m, C.King{}), step, king(b, w, ep, a, z, m)), legal)
  +two = U32.is_eq(C.delta(C.file(a), C.file(z)), 2)
  +q = Pawn.moved(b, w, C.King{}, a, z, m)
  %Equal.sym(Bool, two, False{}, M.step_file(C.delta(C.file(a), C.file(z)), C.delta(C.rank(a), C.rank(z)), K.and_right(U32.is_eq(m, 0), S.king(a, z), yes))) :
    {C.special_squares(q, w, a, z, _, False{}) == q : C.Board}
  {==}

def after(+f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +w: Bool, +ep: U32, +a: U32, +z: U32, +m: U32, +k: C.KindOfMan,
          +ok: S.Good(f, g), +boards: B.Match(f, r, b, c), +ia: R.inside(a), +iz: R.inside(z), +yes: {B.fits(f, r, C.Man{w, k}) == True{} : Bool},
          +legal: {C.geometry(b, 0, w, ep, a, z, m, k) == True{} : Bool},
          put: B.Match(f, r, Pawn.moved(b, w, k, a, z, m), Pawn.moved(c, B.color(r, w), k, S.square(f, a), S.square(f, z), m))) ->
    B.Match(f, r, C.after_piece(b, w, k, a, z, m), C.after_piece(c, B.color(r, w), k, S.square(f, a), S.square(f, z), m)):
  match k:
    case C.Queen{}: put
    case C.Bishop{}: put
    case C.Rook{}: put
    case C.Knight{}: put
    case C.Pawn{}:
      Pawn.after(f, g, r, b, c, w, a, z, m, ok, boards, iz, Geo.facts(f, g, r, w, a, z, ok, ia, iz, yes), put)
    case C.King{}:
      +x = S.square(f, a)
      +y = S.square(f, z)
      +v = B.color(r, w)
      +e = S.ep(f, ep)
      +l = C.geometry(b, 0, w, ep, a, z, m, k)
      +q = C.geometry(c, 0, v, e, x, y, m, k)
      other = Equal.trans(Bool, q, l, True{}, Equal.sym(Bool, l, q, geometry(f, g, r, b, c, w, ep, a, z, m, k, ok, boards, ia, iz, yes)), legal)
      %Equal.sym(C.Board, C.after_piece(b, w, k, a, z, m), Pawn.moved(b, w, k, a, z, m), normal(b, w, ep, a, z, m, legal)) :
        B.Match(f, r, _, C.after_piece(c, v, k, x, y, m))
      %Equal.sym(C.Board, C.after_piece(c, v, k, x, y, m), Pawn.moved(c, v, k, x, y, m), normal(c, v, e, x, y, m, other)) :
        B.Match(f, r, Pawn.moved(b, w, k, a, z, m), _)
      put

def position(b: C.Board, w: Bool, h: Nat, ep: U32) -> C.Position: C.Pos{b, w, 0, ep, h}

def clock(b: C.Board, h: Nat, z: U32, k: C.KindOfMan) -> Nat:
  C.next_clock(h, C.is_pawn(k) || Bool.not(C.vacant(C.at(b, z))))

def next(+b: C.Board, +w: Bool, +h: Nat, +a: U32, +z: U32, m: U32, +k: C.KindOfMan) -> C.Position:
  position(C.after_piece(b, w, k, a, z, m), Bool.not(w), clock(b, h, z, k), Pawn.next_ep(w, k, a, z))

def child(+b: C.Board, +w: Bool, +h: Nat, +a: U32, +z: U32, +m: U32, +k: C.KindOfMan) ->
    {L.child(C.result(b, w, 0, h, a, z, m, k)) == next(b, w, h, a, z, m, k) : C.Position}:
  +lost = U32.or(U32.or(C.choose(C.is_king(k), C.choose(w, 3, 12), 0), C.rook_bit(a)), C.rook_bit(z))
  %Equal.sym(U32, U32.and(0, U32.not(lost)), 0, zero(U32.not(lost))) :
    {C.Pos{C.after_piece(b, w, k, a, z, m), Bool.not(w), _, Pawn.next_ep(w, k, a, z), clock(b, h, z, k)} == next(b, w, h, a, z, m, k) : C.Position}
  {==}

def Next(+f: U32, +r: Bool, +p: C.Position, +q: C.Position) -> Data:
  match p q:
    case C.Pos{+b, +w, _, +e, +h} C.Pos{+c, _, _, _, _}:
      Sigma<&2, &2, B.Match(f, r, b, c), _ => Sigma<&2, &2, {p == position(b, w, h, e) : C.Position},
        _ => {q == position(c, B.color(r, w), h, S.ep(f, e)) : C.Position}>>

def Alike(f: U32, r: Bool, xs: E.Rows, ys: E.Rows) -> Data:
  match xs ys:
    case Nil{} Nil{}: Unit
    case x <> Nil{} y <> Nil{}: Next(f, r, L.child(x), L.child(y))
    case _ _: Empty

def accepted(+f: U32, +r: Bool, +x: C.MoveResult, +y: C.MoveResult, +safe: Bool, step: Next(f, r, L.child(x), L.child(y))) ->
    Alike(f, r, C.accept(safe, x), C.accept(safe, y)):
  match safe:
    case True{}: step
    case False{}: Unit{}

def guard(+b: C.Board, +w: Bool, ep: U32, a: U32, +z: U32, m: U32, owner: Bool, k: C.KindOfMan) -> Bool:
  Bool.not(Bool.xor(w, owner)) && C.target_ok(w, C.at(b, z)) && C.geometry(b, 0, w, ep, a, z, m, k)

def available(+f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +w: Bool, +ep: U32, +a: U32, +z: U32, +m: U32, +owner: Bool, +k: C.KindOfMan,
              +ok: S.Good(f, g), +boards: B.Match(f, r, b, c), +ia: R.inside(a), +iz: R.inside(z), yes: {B.fits(f, r, C.Man{w, k}) == True{} : Bool}) ->
    {guard(b, w, ep, a, z, m, owner, k) == guard(c, B.color(r, w), S.ep(f, ep), S.square(f, a), S.square(f, z), m, B.color(r, owner), k) : Bool}:
  +x = S.square(f, a)
  +y = S.square(f, z)
  +v = B.color(r, w)
  +p = C.at(b, z)
  +l = guard(b, w, ep, a, z, m, owner, k)
  +right = C.geometry(c, 0, v, S.ep(f, ep), x, y, m, k)
  +turn = Bool.not(Bool.xor(w, owner))
  %A.colors(r, w, owner) : {l == Bool.not(_) && C.target_ok(v, C.at(c, y)) && right : Bool}
  %B.image(f, r, p, C.at(c, y), B.cells(f, r, b, c, z, boards, iz)) : {l == turn && C.target_ok(v, _) && right : Bool}
  %A.target(r, w, p) : {l == turn && _ && right : Bool}
  %geometry(f, g, r, b, c, w, ep, a, z, m, k, ok, boards, ia, iz, yes) : {l == turn && C.target_ok(w, p) && _ : Bool}
  {==}

def aligned(+r: Bool, +w: Bool, +d: C.Board, +h: Nat, +j: Nat, +ep: U32, +other: U32,
            same: {h == j : Nat}, dbl: {ep == other : U32}) ->
    {position(d, Bool.not(B.color(r, w)), j, other) == position(d, B.color(r, Bool.not(w)), h, ep) : C.Position}:
  +want = position(d, B.color(r, Bool.not(w)), h, ep)
  %A.opponent(r, w) : {position(d, _, j, other) == want : C.Position}
  %same : {position(d, B.color(r, Bool.not(w)), _, other) == want : C.Position}
  %dbl : {position(d, B.color(r, Bool.not(w)), h, _) == want : C.Position}
  {==}

def consequence(+f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +w: Bool, +h: Nat, +ep: U32, +a: U32, +z: U32, +m: U32, +k: C.KindOfMan,
    +ok: S.Good(f, g), boards: B.Match(f, r, b, c), ia: R.inside(a), +iz: R.inside(z), yes: {B.fits(f, r, C.Man{w, k}) == True{} : Bool},
    legal: {C.geometry(b, 0, w, ep, a, z, m, k) == True{} : Bool},
    done: B.Match(f, r, C.after_piece(b, w, k, a, z, m), C.after_piece(c, B.color(r, w), k, S.square(f, a), S.square(f, z), m))) ->
    Next(f, r, L.child(C.result(b, w, 0, h, a, z, m, k)), L.child(C.result(c, B.color(r, w), 0, h, S.square(f, a), S.square(f, z), m, k))):
  +x = S.square(f, a)
  +y = S.square(f, z)
  +v = B.color(r, w)
  +d = C.after_piece(c, v, k, x, y, m)
  +l = next(b, w, h, a, z, m, k)
  +q = next(c, v, h, x, y, m, k)
  +e = Pawn.next_ep(w, k, a, z)
  +wanted = position(d, B.color(r, Bool.not(w)), clock(b, h, z, k), S.ep(f, e))
  +same = Equal.cong(Bool, Nat, j => C.next_clock(h, C.is_pawn(k) || Bool.not(j)), C.vacant(C.at(b, z)), C.vacant(C.at(c, y)), Pawn.vacant(f, r, b, c, z, boards, iz))
  +dbl = Pawn.double(f, g, r, b, w, ep, a, z, m, k, ok, ia, iz, yes, legal)
  %Equal.sym(C.Position, L.child(C.result(b, w, 0, h, a, z, m, k)), l, child(b, w, h, a, z, m, k)) :
    Next(f, r, _, L.child(C.result(c, v, 0, h, x, y, m, k)))
  %Equal.sym(C.Position, L.child(C.result(c, v, 0, h, x, y, m, k)), q, child(c, v, h, x, y, m, k)) : Next(f, r, l, _)
  (done, ({==}, aligned(r, w, d, clock(b, h, z, k), clock(c, h, y, k), S.ep(f, e), Pawn.next_ep(v, k, x, y), same, dbl)))

def allowed(+f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +w: Bool, +h: Nat, +ep: U32, +a: U32, +z: U32, +tag: Move.Promotion, +owner: Bool, +k: C.KindOfMan,
            +ok: S.Good(f, g), +boards: B.Match(f, r, b, c), +ia: R.inside(a), +iz: R.inside(z), +fit: {B.fits(f, r, C.Man{w, k}) == True{} : Bool},
            +on: Bool, yes: {guard(b, w, ep, a, z, Move.code(tag), owner, k) == on : Bool}) ->
    Alike(f, r, C.accept(on && C.king_safe(64n, C.after_piece(b, w, k, a, z, Move.code(tag)), w), C.result(b, w, 0, h, a, z, Move.code(tag), k)),
      C.accept(on && C.king_safe(64n, C.after_piece(c, B.color(r, w), k, S.square(f, a), S.square(f, z), Move.code(tag)), B.color(r, w)),
        C.result(c, B.color(r, w), 0, h, S.square(f, a), S.square(f, z), Move.code(tag), k))):
  match on:
    case False{}: Unit{}
    case True{}:
      +x = S.square(f, a)
      +y = S.square(f, z)
      +v = B.color(r, w)
      +m = Move.code(tag)
      +p = C.result(b, w, 0, h, a, z, m, k)
      +q = C.result(c, v, 0, h, x, y, m, k)
      +l = C.after_piece(b, w, k, a, z, m)
      +d = C.after_piece(c, v, k, x, y, m)
      +step = K.and_right(Bool.not(Bool.xor(w, owner)) && C.target_ok(w, C.at(b, z)), C.geometry(b, 0, w, ep, a, z, m, k), yes)
      +put = Pawn.placed(f, g, r, b, c, w, k, a, z, tag, ok, boards, ia, iz, fit)
      +moved = after(f, g, r, b, c, w, ep, a, z, m, k, ok, boards, ia, iz, fit, step, put)
      +valid = C.king_safe(64n, l, w)
      %A.safe(f, g, r, l, d, w, ok, moved) : Alike(f, r, C.accept(valid, p), C.accept(_, q))
      accepted(f, r, p, q, valid, consequence(f, g, r, b, c, w, h, ep, a, z, m, k, ok, boards, ia, iz, fit, step, moved))

def candidate(+f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +w: Bool, +h: Nat, +ep: U32, +a: U32, +z: U32, +tag: Move.Promotion, +piece: C.Cell,
             +ok: S.Good(f, g), +boards: B.Match(f, r, b, c), +ia: R.inside(a), +iz: R.inside(z), +fit: {B.fits(f, r, piece) == True{} : Bool}) ->
    Alike(f, r, C.candidate(b, w, 0, ep, h, a, z, Move.code(tag), piece),
      C.candidate(c, B.color(r, w), 0, S.ep(f, ep), h, S.square(f, a), S.square(f, z), Move.code(tag), B.paint(r, piece))):
  match piece:
    case C.Vacant{}: Unit{}
    case C.Man{+owner, +k}:
      +x = S.square(f, a)
      +y = S.square(f, z)
      +v = B.color(r, w)
      +m = Move.code(tag)
      +p = C.result(b, w, 0, h, a, z, m, k)
      +q = C.result(c, v, 0, h, x, y, m, k)
      +left = guard(b, w, ep, a, z, m, owner, k)
      +l = C.king_safe(64n, C.after_piece(b, w, k, a, z, m), w)
      +d = C.king_safe(64n, C.after_piece(c, v, k, x, y, m), v)
      %available(f, g, r, b, c, w, ep, a, z, m, owner, k, ok, boards, ia, iz, fit) :
        Alike(f, r, C.accept(left && l, p), C.accept(_ && d, q))
      allowed(f, g, r, b, c, w, h, ep, a, z, tag, owner, k, ok, boards, ia, iz, fit, left, {==})

def same_move(+f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +w: Bool, +h: Nat, +ep: U32, +a: U32, +z: U32, +tag: Move.Promotion,
              +ok: S.Good(f, g), +boards: B.Match(f, r, b, c), +ia: R.inside(a), +iz: R.inside(z)) ->
    Alike(f, r, C.reference(position(b, w, h, ep), C.Step{a, z, Move.code(tag)}),
      C.reference(position(c, B.color(r, w), h, S.ep(f, ep)), C.Step{S.square(f, a), S.square(f, z), Move.code(tag)})):
  +x = S.square(f, a)
  +y = S.square(f, z)
  +v = B.color(r, w)
  +e = S.ep(f, ep)
  +m = Move.code(tag)
  +p = C.at(b, a)
  +q = C.at(c, x)
  +cell = B.cells(f, r, b, c, a, boards, ia)
  +first = B.allowed(f, r, p, q, cell)
  +eq = B.image(f, r, p, q, cell)
  +ix = S.inside(f, g, a, ok, ia)
  +iy = S.inside(f, g, z, ok, iz)
  +left = U32.is_lt(a, 64) && U32.is_lt(z, 64)
  +right = U32.is_lt(x, 64) && U32.is_lt(y, 64)
  %Equal.sym(Bool, left, True{}, R.holds(U32.is_lt(a, 64), U32.is_lt(z, 64), ia, iz)) :
    Alike(f, r, C.on_board(_, b, w, 0, ep, h, a, z, m), C.on_board(right, c, v, 0, e, h, x, y, m))
  %Equal.sym(Bool, right, True{}, R.holds(U32.is_lt(x, 64), U32.is_lt(y, 64), ix, iy)) :
    Alike(f, r, C.candidate(b, w, 0, ep, h, a, z, m, p), C.on_board(_, c, v, 0, e, h, x, y, m))
  %eq : Alike(f, r, C.candidate(b, w, 0, ep, h, a, z, m, p), C.candidate(c, v, 0, e, h, x, y, m, _))
  candidate(f, g, r, b, c, w, h, ep, a, z, tag, p, ok, boards, ia, iz, first)
