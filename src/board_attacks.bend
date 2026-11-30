import Base
import ../laws/move_rules.bend as C

# The reference tests every square on a line. Empty squares never obstruct it.
def clear(board: C.Board, +square: U32, +a: U32, +b: U32) -> Bool:
  match board:
    case Nil{}: True{}
    case C.Vacant{} <> rest: U32.is_ge(square, 64) || clear(rest, U32.inc(square), a, b)
    case C.Man{_, _} <> rest:
      U32.is_ge(square, 64) || (Bool.not(C.between(a, b, square)) && clear(rest, U32.inc(square), a, b))

def clear_exact(+board: C.Board, +square: U32, +a: U32, +b: U32) -> {clear(board, square, a, b) == C.clear(board, square, a, b) : Bool}:
  match board:
    case Nil{}: {==}
    case C.Vacant{} <> +rest:
      Equal.cong(Bool, Bool, v => U32.is_ge(square, 64) || v, clear(rest, U32.inc(square), a, b),
        C.clear(rest, U32.inc(square), a, b), clear_exact(rest, U32.inc(square), a, b))
    case C.Man{_, _} <> +rest:
      Equal.cong(Bool, Bool, v => U32.is_ge(square, 64) || (Bool.not(C.between(a, b, square)) && v),
        clear(rest, U32.inc(square), a, b), C.clear(rest, U32.inc(square), a, b), clear_exact(rest, U32.inc(square), a, b))

def line(aligned: Bool, board: C.Board, a: U32, b: U32) -> Bool:
  match aligned:
    case False{}: False{}
    case True{}: clear(board, 0, a, b)

def line_exact(+aligned: Bool, +board: C.Board, +a: U32, +b: U32) ->
    {line(aligned, board, a, b) == aligned && C.clear(board, 0, a, b) : Bool}:
  match aligned:
    case False{}: {==}
    case True{}: clear_exact(board, 0, a, b)

def diagonal(+a: U32, +b: U32) -> Bool:
  U32.is_ne(a, b) && U32.is_eq(C.delta(C.file(a), C.file(b)), C.delta(C.rank(a), C.rank(b)))

def straight(+a: U32, +b: U32) -> Bool:
  U32.is_ne(a, b) && (U32.is_eq(C.file(a), C.file(b)) || U32.is_eq(C.rank(a), C.rank(b)))

def queen_line(+a: U32, +b: U32) -> Bool:
  +x = C.delta(C.file(a), C.file(b))
  +y = C.delta(C.rank(a), C.rank(b))
  U32.is_ne(a, b) && (U32.is_eq(x, 0) || U32.is_eq(y, 0) || U32.is_eq(x, y))

def attacks(board: C.Board, w: Bool, k: C.KindOfMan, +a: U32, +b: U32) -> Bool:
  match k:
    case C.Bishop{}: line(diagonal(a, b), board, a, b)
    case C.Rook{}: line(straight(a, b), board, a, b)
    case C.Queen{}: line(queen_line(a, b), board, a, b)
    case other: C.attacks_from(board, w, other, a, b)

def attacks_exact(+board: C.Board, +w: Bool, +k: C.KindOfMan, +a: U32, +b: U32) ->
    {attacks(board, w, k, a, b) == C.attacks_from(board, w, k, a, b) : Bool}:
  match k:
    case C.Bishop{}: line_exact(diagonal(a, b), board, a, b)
    case C.Rook{}: line_exact(straight(a, b), board, a, b)
    case C.Queen{}: line_exact(queen_line(a, b), board, a, b)
    case C.Pawn{}: {==}
    case C.King{}: {==}
    case C.Knight{}: {==}

def home_path(+w: Bool, +a: U32, +b: U32, rights: U32) -> Bool:
  U32.is_eq(a, C.choose(w, 4, 60)) && U32.is_eq(C.rank(a), C.rank(b)) &&
    U32.is_eq(C.delta(C.file(a), C.file(b)), 2) && C.has_right(rights, C.castle_rook(a, b))

def castle(possible: Bool, board: C.Board, rights: U32, w: Bool, a: U32, b: U32) -> Bool:
  match possible:
    case False{}: False{}
    case True{}: C.castle(board, rights, w, a, b)

def castle_exact(+possible: Bool, +board: C.Board, +rights: U32, +w: Bool, +a: U32, +b: U32,
    same: {home_path(w, a, b, rights) == possible : Bool}) ->
    {castle(possible, board, rights, w, a, b) == C.castle(board, rights, w, a, b) : Bool}:
  match possible:
    case True{}: {==}
    case False{}:
      +r = C.castle_rook(a, b)
      %Equal.sym(Bool, home_path(w, a, b, rights), False{}, same) :
        {False{} == _ && C.owns(~C.is_rook, w, C.at(board, r)) && C.clear(board, 0, a, r) &&
          Bool.not(C.attacked(board, 64n, Bool.not(w), a)) && Bool.not(C.attacked(board, 64n, Bool.not(w), ((a + b) / 2 : U32))) : Bool}
      {==}

def pawn_step(+board: C.Board, +w: Bool, +ep: U32, +a: U32, +b: U32) -> Bool:
  +empty = C.vacant(C.at(board, b))
  double = U32.is_eq(C.rank(a), C.choose(w, 1, 6)) && C.advance(w, a, b, 2)
  (U32.is_eq(C.file(a), C.file(b)) && empty && (C.advance(w, a, b, 1) || line(double, board, a, b))) ||
    (C.attacks_from(board, w, C.Pawn{}, a, b) && (Bool.not(empty) ||
      (U32.is_eq(b, ep) && U32.is_eq(C.rank(a), C.choose(w, 4, 3)) && C.owns(~C.is_pawn, Bool.not(w), C.at(board, C.beside(a, b))))))

def pawn_exact(+board: C.Board, +w: Bool, +ep: U32, +a: U32, +b: U32) -> {pawn_step(board, w, ep, a, b) == C.pawn_step(board, w, ep, a, b) : Bool}:
  +empty = C.vacant(C.at(board, b))
  +double = U32.is_eq(C.rank(a), C.choose(w, 1, 6)) && C.advance(w, a, b, 2)
  +capture = C.attacks_from(board, w, C.Pawn{}, a, b) && (Bool.not(empty) ||
    (U32.is_eq(b, ep) && U32.is_eq(C.rank(a), C.choose(w, 4, 3)) && C.owns(~C.is_pawn, Bool.not(w), C.at(board, C.beside(a, b)))))
  Equal.cong(Bool, Bool, v => (U32.is_eq(C.file(a), C.file(b)) && empty && (C.advance(w, a, b, 1) || v)) || capture,
    line(double, board, a, b), double && C.clear(board, 0, a, b), line_exact(double, board, a, b))

def promotion(+w: Bool, b: U32, +z: U32) -> Bool:
  Bool.not(Bool.xor(U32.is_eq(C.rank(b), C.choose(w, 7, 0)), U32.is_ne(z, 0))) && U32.is_le(z, 4)

def pawn(ok: Bool, b: C.Board, w: Bool, ep: U32, a: U32, dst: U32) -> Bool:
  match ok:
    case False{}: False{}
    case True{}: pawn_step(b, w, ep, a, dst)

def pawn_geometry(+ok: Bool, +b: C.Board, +w: Bool, +ep: U32, +a: U32, +dst: U32) ->
    {pawn(ok, b, w, ep, a, dst) == ok && C.pawn_step(b, w, ep, a, dst) : Bool}:
  match ok:
    case False{}: {==}
    case True{}: pawn_exact(b, w, ep, a, dst)

def geometry(+board: C.Board, +r: U32, +w: Bool, ep: U32, +a: U32, +b: U32, +z: U32, k: C.KindOfMan) -> Bool:
  match k:
    case C.Pawn{}: pawn(promotion(w, b, z), board, w, ep, a, b)
    case C.King{}: U32.is_eq(z, 0) && (C.attacks_from(board, w, C.King{}, a, b) || castle(home_path(w, a, b, r), board, r, w, a, b))
    case other: U32.is_eq(z, 0) && attacks(board, w, other, a, b)

def geometry_exact(+board: C.Board, +r: U32, +w: Bool, +ep: U32, +a: U32, +b: U32, +z: U32, +k: C.KindOfMan) ->
    {geometry(board, r, w, ep, a, b, z, k) == C.geometry(board, r, w, ep, a, b, z, k) : Bool}:
  match k:
    case C.Pawn{}: pawn_geometry(promotion(w, b, z), board, w, ep, a, b)
    case C.King{}:
      +possible = home_path(w, a, b, r)
      Equal.cong(Bool, Bool, v => U32.is_eq(z, 0) && (C.attacks_from(board, w, C.King{}, a, b) || v),
        castle(possible, board, r, w, a, b), C.castle(board, r, w, a, b), castle_exact(possible, board, r, w, a, b, {==}))
    case C.Knight{}: {==}
    case C.Bishop{}: Equal.cong(Bool, Bool, v => U32.is_eq(z, 0) && v, line(diagonal(a, b), board, a, b), C.attacks_from(board, w, C.Bishop{}, a, b), line_exact(diagonal(a, b), board, a, b))
    case C.Rook{}: Equal.cong(Bool, Bool, v => U32.is_eq(z, 0) && v, line(straight(a, b), board, a, b), C.attacks_from(board, w, C.Rook{}, a, b), line_exact(straight(a, b), board, a, b))
    case C.Queen{}: Equal.cong(Bool, Bool, v => U32.is_eq(z, 0) && v, line(queen_line(a, b), board, a, b), C.attacks_from(board, w, C.Queen{}, a, b), line_exact(queen_line(a, b), board, a, b))
