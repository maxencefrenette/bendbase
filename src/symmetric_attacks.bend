import Base
import ../laws/move_rules.bend as C
import ./board_symmetry.bend as S
import ./square_range.bend as R
import ./mapped_board.bend as B
import ./pawn_geometry.bend as Pawn
import ./occupied_squares.bend as O
import ./sparse_attacks.bend as A
import ./board_attacks.bend as D
import ./king_safety.bend as K
import ./kvk_move.bend as M

def opponent(+r: Bool, +w: Bool) -> {B.color(r, Bool.not(w)) == Bool.not(B.color(r, w)) : Bool}:
  match r w:
    case False{} _: {==}
    case True{} True{}: {==}
    case True{} False{}: {==}

def colors(+r: Bool, +w: Bool, +v: Bool) -> {Bool.xor(w, v) == Bool.xor(B.color(r, w), B.color(r, v)) : Bool}:
  match r w v:
    case False{} _ _: {==}
    case True{} True{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} False{} False{}: {==}

def vacant(+r: Bool, +c: C.Cell) -> {C.vacant(c) == C.vacant(B.paint(r, c)) : Bool}:
  match c:
    case C.Vacant{}: {==}
    case C.Man{_, _}: {==}

def target(+r: Bool, +w: Bool, +c: C.Cell) -> {C.target_ok(w, c) == C.target_ok(B.color(r, w), B.paint(r, c)) : Bool}:
  match c:
    case C.Vacant{}: {==}
    case C.Man{+v, +k}:
      Equal.cong(Bool, Bool, x => x && Bool.not(C.is_king(k)), Bool.xor(v, w), Bool.xor(B.color(r, v), B.color(r, w)), colors(r, v, w))

def owns(+r: Bool, +w: Bool, +c: C.Cell) -> {C.owns(~C.is_king, w, c) == C.owns(~C.is_king, B.color(r, w), B.paint(r, c)) : Bool}:
  match c:
    case C.Vacant{}: {==}
    case C.Man{+v, +k}:
      Equal.cong(Bool, Bool, x => Bool.not(x) && C.is_king(k), Bool.xor(v, w), Bool.xor(B.color(r, v), B.color(r, w)), colors(r, v, w))

# Express line clearance as a universal test on the occupied squares.
type Path is Data:
  Path{b: C.Board, a: U32, z: U32}

def free(+p: Path, +s: U32) -> Bool:
  match p:
    case Path{b, a, z}: C.vacant(C.at(b, s)) || Bool.not(C.between(a, z, s))

def clear_cons(+a: U32, +z: U32, +s: U32, +c: C.Cell, +xs: O.Men) ->
    {(C.vacant(c) || Bool.not(C.between(a, z, s))) && A.clear(xs, a, z) == A.clear(O.keep(c, s, xs), a, z) : Bool}:
  match c:
    case C.Vacant{}: {==}
    case C.Man{_, _}: {==}

def clear_at(+n: Nat, +b: C.Board, +a: U32, +z: U32) ->
    {R.every(~Path, ~free, n, Path{b, a, z}) == A.clear(O.gather(O.reference_sites(n), b, []), a, z) : Bool}:
  match n:
    case 0n: {==}
    case 1n++j:
      +s = U32.from_nat(j)
      +p = {Path{b, a, z} : Path}
      +xs = O.gather(O.reference_sites(j), b, [])
      %Equal.sym(Bool, R.every(~Path, ~free, j, p), A.clear(xs, a, z), clear_at(j, b, a, z)) :
        {free(p, s) && _ == A.clear(O.keep(C.at(b, s), s, xs), a, z) : Bool}
      clear_cons(a, z, s, C.at(b, s), xs)

def clear_exact(+b: C.Board, +a: U32, +z: U32) ->
    {R.every(~Path, ~free, 64n, Path{b, a, z}) == C.clear(b, 0, a, z) : Bool}:
  +p = {Path{b, a, z} : Path}
  +v = C.clear(b, 0, a, z)
  %Equal.sym(Bool, R.every(~Path, ~free, 64n, p), A.clear(O.gather(O.reference_sites(64n), b, []), a, z), clear_at(64n, b, a, z)) : {_ == v : Bool}
  %O.occupied_exact(b) : {A.clear(_, a, z) == v : Bool}
  Equal.trans(Bool, A.clear(O.occupied(b), a, z), v && True{}, v, A.collected(64n, 0, b, a, z, [], {==}), A.identity(v))

def clear_square(+f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +a: U32, +z: U32, +s: U32,
    ok: S.Good(f, g), boards: B.Match(f, r, b, c), ia: R.inside(a), iz: R.inside(z), +on: R.inside(s)) ->
    {free(Path{b, a, z}, s) == free(Path{c, S.square(f, a), S.square(f, z)}, S.square(f, s)) : Bool}:
  +x = C.at(b, s)
  +y = C.at(c, S.square(f, s))
  +p = C.between(a, z, s)
  +q = C.between(S.square(f, a), S.square(f, z), S.square(f, s))
  %B.image(f, r, x, y, B.cells(f, r, b, c, s, boards, on)) : {C.vacant(x) || Bool.not(p) == C.vacant(_) || Bool.not(q) : Bool}
  %vacant(r, x) : {C.vacant(x) || Bool.not(p) == _ || Bool.not(q) : Bool}
  Equal.cong(Bool, Bool, v => C.vacant(x) || Bool.not(v), p, q, S.middle(f, g, a, z, s, ok, ia, iz, on))

def clear(+f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +a: U32, +z: U32,
          +ok: S.Good(f, g), +boards: B.Match(f, r, b, c), +ia: R.inside(a), +iz: R.inside(z)) ->
    {C.clear(b, 0, a, z) == C.clear(c, 0, S.square(f, a), S.square(f, z)) : Bool}:
  +x = S.square(f, a)
  +y = S.square(f, z)
  %clear_exact(b, a, z) : {_ == C.clear(c, 0, x, y) : Bool}
  %clear_exact(c, x, y) : {R.every(~Path, ~free, 64n, Path{b, a, z}) == _ : Bool}
  S.permute(~Path, ~free, f, g, Path{b, a, z}, Path{c, x, y}, ok, +s => on => clear_square(f, g, r, b, c, a, z, s, ok, boards, ia, iz, on))

def leapers(+a: U32, +b: U32, +x: U32, +y: U32, yes: {S.pattern(a, b, x, y) == True{} : Bool}) ->
    {S.leaps(a, b, x, y) == True{} : Bool}:
  K.and_left(S.leaps(a, b, x, y), S.rays(a, b, x, y), yes)

def sliders(+a: U32, +b: U32, +x: U32, +y: U32, yes: {S.pattern(a, b, x, y) == True{} : Bool}) ->
    {S.rays(a, b, x, y) == True{} : Bool}:
  K.and_right(S.leaps(a, b, x, y), S.rays(a, b, x, y), yes)

def slide(+p: Bool, +q: Bool, +a: Bool, +b: Bool, eq: {S.same(p, q) == True{} : Bool}, open: {a == b : Bool}) ->
    {p && a == q && b : Bool}:
  %S.agree(p, q, eq) : {p && a == _ && b : Bool}
  Equal.cong(Bool, Bool, v => p && v, a, b, open)

def ray(+a: U32, +z: U32, +x: U32, +y: U32, yes: {S.rays(a, z, x, y) == True{} : Bool}) ->
    {S.same(D.diagonal(a, z), D.diagonal(x, y)) && S.same(D.queen_line(a, z), D.queen_line(x, y)) == True{} : Bool}:
  K.and_right(S.same(D.straight(a, z), D.straight(x, y)), S.same(D.diagonal(a, z), D.diagonal(x, y)) && S.same(D.queen_line(a, z), D.queen_line(x, y)), yes)

def attacks(+b: C.Board, +c: C.Board, +w: Bool, +v: Bool, +k: C.KindOfMan, +a: U32, +z: U32, +x: U32, +y: U32,
           shape: {S.pattern(a, z, x, y) == True{} : Bool}, open: {C.clear(b, 0, a, z) == C.clear(c, 0, x, y) : Bool},
           no: {C.is_pawn(k) == False{} : Bool}) ->
    {C.attacks_from(b, w, k, a, z) == C.attacks_from(c, v, k, x, y) : Bool}:
  match k:
    case C.Pawn{}: Empty.absurd({C.attacks_from(b, w, k, a, z) == C.attacks_from(c, v, k, x, y) : Bool}, M.absurd_bool(Equal.sym(Bool, True{}, False{}, no)))
    case C.King{}:
      S.agree(S.king(a, z), S.king(x, y), K.and_left(S.same(S.king(a, z), S.king(x, y)), S.same(S.knight(a, z), S.knight(x, y)), leapers(a, z, x, y, shape)))
    case C.Knight{}:
      S.agree(S.knight(a, z), S.knight(x, y), K.and_right(S.same(S.king(a, z), S.king(x, y)), S.same(S.knight(a, z), S.knight(x, y)), leapers(a, z, x, y, shape)))
    case C.Rook{}:
      slide(D.straight(a, z), D.straight(x, y), C.clear(b, 0, a, z), C.clear(c, 0, x, y),
        K.and_left(S.same(D.straight(a, z), D.straight(x, y)), S.same(D.diagonal(a, z), D.diagonal(x, y)) && S.same(D.queen_line(a, z), D.queen_line(x, y)), sliders(a, z, x, y, shape)), open)
    case C.Bishop{}:
      slide(D.diagonal(a, z), D.diagonal(x, y), C.clear(b, 0, a, z), C.clear(c, 0, x, y),
        K.and_left(S.same(D.diagonal(a, z), D.diagonal(x, y)), S.same(D.queen_line(a, z), D.queen_line(x, y)), ray(a, z, x, y, sliders(a, z, x, y, shape))), open)
    case C.Queen{}:
      slide(D.queen_line(a, z), D.queen_line(x, y), C.clear(b, 0, a, z), C.clear(c, 0, x, y),
        K.and_right(S.same(D.diagonal(a, z), D.diagonal(x, y)), S.same(D.queen_line(a, z), D.queen_line(x, y)), ray(a, z, x, y, sliders(a, z, x, y, shape))), open)

def officer(+f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +w: Bool, +k: C.KindOfMan, +a: U32, +z: U32,
           +ok: S.Good(f, g), +boards: B.Match(f, r, b, c), +ia: R.inside(a), +iz: R.inside(z), no: {C.is_pawn(k) == False{} : Bool}) ->
    {C.attacks_from(b, w, k, a, z) == C.attacks_from(c, B.color(r, w), k, S.square(f, a), S.square(f, z)) : Bool}:
  attacks(b, c, w, B.color(r, w), k, a, z, S.square(f, a), S.square(f, z), S.geometry(f, g, a, z, ok, ia, iz), clear(f, g, r, b, c, a, z, ok, boards, ia, iz), no)

def attack(+f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +w: Bool, +k: C.KindOfMan, +a: U32, +z: U32,
           +ok: S.Good(f, g), +boards: B.Match(f, r, b, c), +ia: R.inside(a), +iz: R.inside(z),
           allowed: {Bool.not(C.is_pawn(k)) || S.compatible(f, r) == True{} : Bool}) ->
    {C.attacks_from(b, w, k, a, z) == C.attacks_from(c, B.color(r, w), k, S.square(f, a), S.square(f, z)) : Bool}:
  match k:
    case C.Pawn{}:
      Pawn.hits(f, w, a, z, B.color(r, w), S.square(f, a), S.square(f, z), Pawn.facts(f, g, r, w, a, z, ok, ia, iz, allowed))
    case C.King{}: officer(f, g, r, b, c, w, k, a, z, ok, boards, ia, iz, {==})
    case C.Knight{}: officer(f, g, r, b, c, w, k, a, z, ok, boards, ia, iz, {==})
    case C.Bishop{}: officer(f, g, r, b, c, w, k, a, z, ok, boards, ia, iz, {==})
    case C.Rook{}: officer(f, g, r, b, c, w, k, a, z, ok, boards, ia, iz, {==})
    case C.Queen{}: officer(f, g, r, b, c, w, k, a, z, ok, boards, ia, iz, {==})

def threat(+f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +w: Bool, +a: U32, +z: U32, +p: C.Cell,
           ok: S.Good(f, g), boards: B.Match(f, r, b, c), ia: R.inside(a), iz: R.inside(z), no: {B.fits(f, r, p) == True{} : Bool}) ->
    {C.attacker(b, w, a, z, p) == C.attacker(c, B.color(r, w), S.square(f, a), S.square(f, z), B.paint(r, p)) : Bool}:
  match p:
    case C.Vacant{}: {==}
    case C.Man{+v, +k}:
      +next = C.attacks_from(c, B.color(r, v), k, S.square(f, a), S.square(f, z))
      %colors(r, v, w) : {C.attacker(b, w, a, z, p) == Bool.not(_) && next : Bool}
      Equal.cong(Bool, Bool, t => Bool.not(Bool.xor(v, w)) && t, C.attacks_from(b, v, k, a, z), next, attack(f, g, r, b, c, v, k, a, z, ok, boards, ia, iz, no))

type Threats is Data:
  Threats{b: C.Board, w: Bool, z: U32}

def quiet(+t: Threats, +a: U32) -> Bool:
  match t:
    case Threats{+b, w, z}: Bool.not(C.attacker(b, w, a, z, C.at(b, a)))

def neither(+x: Bool, +y: Bool) -> {Bool.not(x) && Bool.not(y) == Bool.not(x || y) : Bool}:
  match x:
    case True{}: {==}
    case False{}: {==}

def empty(+n: Nat, +w: Bool, +z: U32) -> {R.every(~Threats, ~quiet, n, Threats{[], w, z}) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n++j: empty(j, w, z)

def unthreatened(+n: Nat, +b: C.Board, +w: Bool, +z: U32) ->
    {R.every(~Threats, ~quiet, n, Threats{b, w, z}) == Bool.not(C.attacked(b, n, w, z)) : Bool}:
  match n b:
    case 0n Nil{}: {==}
    case 0n _ <> _: {==}
    case 1n++j Nil{}: empty(j, w, z)
    case 1n++j _ <> _:
      +t = {Threats{b, w, z} : Threats}
      +a = U32.from_nat(j)
      +v = C.attacked(b, j, w, z)
      %Equal.sym(Bool, R.every(~Threats, ~quiet, j, t), Bool.not(v), unthreatened(j, b, w, z)) :
        {quiet(t, a) && _ == Bool.not(C.attacked(b, 1n+j, w, z)) : Bool}
      neither(C.attacker(b, w, a, z, C.at(b, a)), v)

def quiet_at(+f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +w: Bool, +a: U32, +z: U32,
           +ok: S.Good(f, g), +boards: B.Match(f, r, b, c), +ia: R.inside(a), +iz: R.inside(z)) ->
    {quiet(Threats{b, w, z}, a) == quiet(Threats{c, B.color(r, w), S.square(f, z)}, S.square(f, a)) : Bool}:
  +x = S.square(f, a)
  +y = S.square(f, z)
  +v = B.color(r, w)
  +piece = C.at(b, a)
  +pair = B.cells(f, r, b, c, a, boards, ia)
  %B.image(f, r, piece, C.at(c, x), pair) : {quiet(Threats{b, w, z}, a) == Bool.not(C.attacker(c, v, x, y, _)) : Bool}
  Equal.cong(Bool, Bool, Bool.not, C.attacker(b, w, a, z, piece), C.attacker(c, v, x, y, B.paint(r, piece)),
    threat(f, g, r, b, c, w, a, z, piece, ok, boards, ia, iz, B.allowed(f, r, piece, C.at(c, x), pair)))

def safe_target(+f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +w: Bool, +z: U32,
           +ok: S.Good(f, g), +boards: B.Match(f, r, b, c), +iz: R.inside(z)) ->
    {Bool.not(C.attacked(b, 64n, w, z)) == Bool.not(C.attacked(c, 64n, B.color(r, w), S.square(f, z))) : Bool}:
  +v = B.color(r, w)
  +y = S.square(f, z)
  %unthreatened(64n, b, w, z) : {_ == Bool.not(C.attacked(c, 64n, v, y)) : Bool}
  %unthreatened(64n, c, v, y) : {R.every(~Threats, ~quiet, 64n, Threats{b, w, z}) == _ : Bool}
  S.permute(~Threats, ~quiet, f, g, Threats{b, w, z}, Threats{c, v, y}, ok,
    +a => ia => quiet_at(f, g, r, b, c, w, a, z, ok, boards, ia, iz))

type Defense is Data:
  Defense{b: C.Board, w: Bool}

def protected(+d: Defense, +s: U32) -> Bool:
  match d:
    case Defense{+b, +w}: K.clear_square(b, w, s)

def defended(+n: Nat, +b: C.Board, +w: Bool) ->
    {R.every(~Defense, ~protected, n, Defense{b, w}) == C.king_safe(n, b, w) : Bool}:
  match n:
    case 0n: {==}
    case 1n++j:
      +d = {Defense{b, w} : Defense}
      Equal.cong(Bool, Bool, v => protected(d, U32.from_nat(j)) && v,
        R.every(~Defense, ~protected, j, d), C.king_safe(j, b, w), defended(j, b, w))

def guarded(+f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +w: Bool, +s: U32,
           +ok: S.Good(f, g), +boards: B.Match(f, r, b, c), +on: R.inside(s)) ->
    {K.clear_square(b, w, s) == K.clear_square(c, B.color(r, w), S.square(f, s)) : Bool}:
  +v = B.color(r, w)
  +y = S.square(f, s)
  +x = C.at(b, s)
  +mine = C.owns(~C.is_king, w, x)
  %B.image(f, r, x, C.at(c, y), B.cells(f, r, b, c, s, boards, on)) :
    {K.clear_square(b, w, s) == Bool.not(C.owns(~C.is_king, v, _)) || Bool.not(C.attacked(c, 64n, Bool.not(v), y)) : Bool}
  %owns(r, w, x) : {K.clear_square(b, w, s) == Bool.not(_) || Bool.not(C.attacked(c, 64n, Bool.not(v), y)) : Bool}
  %opponent(r, w) : {K.clear_square(b, w, s) == Bool.not(mine) || Bool.not(C.attacked(c, 64n, _, y)) : Bool}
  Equal.cong(Bool, Bool, t => Bool.not(mine) || t, Bool.not(C.attacked(b, 64n, Bool.not(w), s)),
    Bool.not(C.attacked(c, 64n, B.color(r, Bool.not(w)), y)), safe_target(f, g, r, b, c, Bool.not(w), s, ok, boards, on))

def safe(+f: U32, +g: U32, +r: Bool, +b: C.Board, +c: C.Board, +w: Bool,
         +ok: S.Good(f, g), +boards: B.Match(f, r, b, c)) ->
    {C.king_safe(64n, b, w) == C.king_safe(64n, c, B.color(r, w)) : Bool}:
  +v = B.color(r, w)
  %defended(64n, b, w) : {_ == C.king_safe(64n, c, v) : Bool}
  %defended(64n, c, v) : {R.every(~Defense, ~protected, 64n, Defense{b, w}) == _ : Bool}
  S.permute(~Defense, ~protected, f, g, Defense{b, w}, Defense{c, v}, ok,
    +s => on => guarded(f, g, r, b, c, w, s, ok, boards, on))
