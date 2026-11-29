import Base

# Reference predicates for orthodox chess. Squares run from a1 = 0 to h8 = 63.
# 64 denotes an absent en passant target. White advances toward rank 8.
type KindOfMan is Data:
  Pawn{}
  Knight{}
  Bishop{}
  Rook{}
  Queen{}
  King{}

type Cell is Data:
  Vacant{}
  Man{white: Bool, kind: KindOfMan}

type Move is Data:
  Step{src: U32, dst: U32, promotion: U32}

# Promotion codes: 0 ordinary, 1 knight, 2 bishop, 3 rook, 4 queen.
def promoted(code: U32) -> KindOfMan:
  match code:
    case 1: Knight{}
    case 2: Bishop{}
    case 3: Rook{}
    case _: Queen{}

def is_king(k: KindOfMan) -> Bool:
  match k:
    case King{}: True{}
    case _: False{}

def is_pawn(k: KindOfMan) -> Bool:
  match k:
    case Pawn{}: True{}
    case _: False{}

def is_rook(k: KindOfMan) -> Bool:
  match k:
    case Rook{}: True{}
    case _: False{}

def vacant(c: Cell) -> Bool:
  match c:
    case Vacant{}: True{}
    case _: False{}

def file(s: U32) -> U32: (s % 8 : U32)
def rank(s: U32) -> U32: (s / 8 : U32)
def delta(+a: U32, +b: U32) -> U32: (U32.max(a, b) - U32.min(a, b) : U32)

# Strictly between on the straight segment. All coordinates here are on-board.
def between(+a: U32, +b: U32, +s: U32) -> Bool:
  +x = file(s)
  +y = rank(s)
  +ax = file(a)
  +ay = rank(a)
  +bx = file(b)
  +by = rank(b)
  U32.is_ne(s, a) && U32.is_ne(s, b) &&
    (U32.min(ax, bx) <= x : U32) && (x <= U32.max(ax, bx) : U32) &&
    (U32.min(ay, by) <= y : U32) && (y <= U32.max(ay, by) : U32) &&
    U32.is_eq(((x - ax) * (by - ay) : U32), ((y - ay) * (bx - ax) : U32))

# Each list element is one square, in rank order starting at a1.
def Board() -> Data: List<&2, Cell>

def get_cell(c: Maybe<&2, Cell>) -> Cell:
  match c:
    case None{}: Vacant{}
    case Some{x}: x

def at(board: Board, s: U32) -> Cell:
  get_cell(List.get(&2, Cell, board, U32.to_nat(s)))

def put(board: Board, s: U32, c: Cell) -> Board:
  List.set(&2, Cell, board, U32.to_nat(s), c)

def clear_from(n: Nat, +board: Board, +a: U32, +b: U32) -> Bool:
  match n:
    case 0n: True{}
    case 1n++p:
      +s = U32.from_nat(p)
      (Bool.not(between(a, b, s)) || vacant(at(board, s))) && clear_from(p, board, a, b)

def clear(board: Board, a: U32, b: U32) -> Bool:
  match board:
    case Nil{}: clear_from(64n, [], a, b)
    case c <> tail: clear_from(64n, c <> tail, a, b)

def choose(white: Bool, a: U32, b: U32) -> U32:
  match white:
    case True{}: a
    case False{}: b

def advance(+white: Bool, +a: U32, +b: U32, +n: U32) -> Bool:
  (U32.is_eq((rank(a) + n : U32), rank(b)) && white) ||
    (U32.is_eq((rank(b) + n : U32), rank(a)) && Bool.not(white))

def attacks_from_slider(+board: Board, +a: U32, +b: U32) -> Bool:
  +x = delta(file(a), file(b))
  +y = delta(rank(a), rank(b))
  U32.is_ne(a, b) && (U32.is_eq(x, 0) || U32.is_eq(y, 0) || U32.is_eq(x, y)) && clear(board, a, b)

# Attack geometry ignores pins. Pawn attacks are distinct from pawn pushes.
def attacks_from(+board: Board, white: Bool, k: KindOfMan, +a: U32, +b: U32) -> Bool:
  match k:
    case Pawn{}: U32.is_eq(delta(file(a), file(b)), 1) && advance(white, a, b, 1)
    case Knight{}: U32.is_eq((delta(file(a), file(b)) * delta(rank(a), rank(b)) : U32), 2)
    case Bishop{}: U32.is_ne(a, b) && U32.is_eq(delta(file(a), file(b)), delta(rank(a), rank(b))) && clear(board, a, b)
    case Rook{}: U32.is_ne(a, b) && (U32.is_eq(file(a), file(b)) || U32.is_eq(rank(a), rank(b))) && clear(board, a, b)
    case Queen{}: attacks_from_slider(board, a, b)
    case King{}: U32.is_eq(U32.max(delta(file(a), file(b)), delta(rank(a), rank(b))), 1)

def attacker(+board: Board, who: Bool, a: U32, b: U32, c: Cell) -> Bool:
  match c:
    case Vacant{}: False{}
    case Man{+w, k}: Bool.not(Bool.xor(w, who)) && attacks_from(board, w, k, a, b)

def attacked_from(n: Nat, +board: Board, +who: Bool, +s: U32) -> Bool:
  match n:
    case 0n: False{}
    case 1n++p:
      +a = U32.from_nat(p)
      attacker(board, who, a, s, at(board, a)) || attacked_from(p, board, who, s)

def attacked(board: Board, who: Bool, s: U32) -> Bool:
  attacked_from(64n, board, who, s)

def owns(~kind: KindOfMan -> Bool, who: Bool, c: Cell) -> Bool:
  match c:
    case Vacant{}: False{}
    case Man{w, k}: Bool.not(Bool.xor(w, who)) && kind(k)

def target_ok(who: Bool, c: Cell) -> Bool:
  match c:
    case Vacant{}: True{}
    case Man{w, k}: Bool.xor(w, who) && Bool.not(is_king(k))

# For en passant, the captured pawn shares the source rank and target file.
def beside(a: U32, b: U32) -> U32: ((8 * rank(a)) + file(b) : U32)

def pawn_step(+board: Board, +w: Bool, ep: U32, +a: U32, +b: U32) -> Bool:
  +straight = U32.is_eq(file(a), file(b))
  +empty = vacant(at(board, b))
  (straight && empty &&
    (advance(w, a, b, 1) ||
     (U32.is_eq(rank(a), choose(w, 1, 6)) && advance(w, a, b, 2) && clear(board, a, b)))) ||
  (attacks_from(board, w, Pawn{}, a, b) &&
    (Bool.not(empty) || (U32.is_eq(b, ep) && U32.is_eq(rank(a), choose(w, 4, 3)) &&
     owns(~is_pawn, Bool.not(w), at(board, beside(a, b))))))

def castle_rook(+a: U32, b: U32) -> U32:
  ((8 * rank(a)) + choose((a < b : U32), 7, 0) : U32)

# Castling rights use one bit per original rook square (a1, h1, a8, h8).
def rook_bit(r: U32) -> U32:
  match r:
    case 0: 1
    case 7: 2
    case 56: 4
    case 63: 8
    case _: 0

def has_right(rights: U32, r: U32) -> Bool:
  U32.is_ne((rights .&. rook_bit(r) : U32), 0)

# Rights are queried by original rook square. Final-square safety is checked
# on the resulting board for every move, including castling.
def castle(+board: Board, rights: U32, +w: Bool, +a: U32, +b: U32) -> Bool:
  +r = castle_rook(a, b)
  U32.is_eq(a, choose(w, 4, 60)) && U32.is_eq(rank(a), rank(b)) &&
    U32.is_eq(delta(file(a), file(b)), 2) && has_right(rights, r) && owns(~is_rook, w, at(board, r)) &&
    clear(board, a, r) && Bool.not(attacked(board, Bool.not(w), a)) &&
    Bool.not(attacked(board, Bool.not(w), ((a + b) / 2 : U32)))

def geometry(+board: Board, rights: U32, +w: Bool, ep: U32, +a: U32, +b: U32, +promo: U32, k: KindOfMan) -> Bool:
  match k:
    case Pawn{}:
      +last = U32.is_eq(rank(b), choose(w, 7, 0))
      Bool.not(Bool.xor(last, U32.is_ne(promo, 0))) && (promo <= 4 : U32) &&
        pawn_step(board, w, ep, a, b)
    case King{}: U32.is_eq(promo, 0) && (attacks_from(board, w, King{}, a, b) || castle(board, rights, w, a, b))
    case other: U32.is_eq(promo, 0) && attacks_from(board, w, other, a, b)

# Board effects for a candidate move.
def landing(w: Bool, k: KindOfMan, +promo: U32) -> Cell:
  match promo:
    case 0: Man{w, k}
    case _: Man{w, promoted(promo)}

def special_squares(+board: Board, w: Bool, +a: U32, +b: U32, castle_move: Bool, ep: Bool) -> Board:
  match castle_move ep:
    case True{} _:
      put(put(board, castle_rook(a, b), Vacant{}), ((a + b) / 2 : U32), Man{w, Rook{}})
    case False{} True{}: put(board, beside(a, b), Vacant{})
    case False{} False{}: board

def after_piece(+board: Board, +w: Bool, +k: KindOfMan, +a: U32, +b: U32, promo: U32) -> Board:
  castle_move = is_king(k) && U32.is_eq(delta(file(a), file(b)), 2)
  ep = is_pawn(k) && U32.is_ne(file(a), file(b)) && vacant(at(board, b))
  moved = put(put(board, a, Vacant{}), b, landing(w, k, promo))
  special_squares(moved, w, a, b, castle_move, ep)

def king_safe(n: Nat, +board: Board, +w: Bool) -> Bool:
  match n:
    case 0n: True{}
    case 1n++p:
      +s = U32.from_nat(p)
      (Bool.not(owns(~is_king, w, at(board, s))) || Bool.not(attacked(board, Bool.not(w), s))) &&
        king_safe(p, board, w)

def same(a: Move, b: Move) -> Bool:
  match a b:
    case Step{x, y, k} Step{i, j, l}: U32.is_eq(x, i) && U32.is_eq(y, j) && U32.is_eq(k, l)

# Independent reference state for a well-formed chess position (64 cells).
type Position is Data:
  Pos{board: Board, white: Bool, rights: U32, ep: U32, halfmoves: Nat}

def clock(p: Position) -> Nat:
  match p:
    case Pos{_, _, _, _, h}: h

type MoveResult is Data:
  Played{move: Move, next: Position, zeroing: Bool}

def next_clock(h: Nat, zeroing: Bool) -> Nat:
  match zeroing:
    case True{}: 0n
    case False{}: 1n+h

def accept(ok: Bool, result: MoveResult) -> List<&2, MoveResult>:
  match ok:
    case True{}: [result]
    case False{}: []

# The specification of one candidate move is either [] or its unique child.
def permitted(+board: Board, +w: Bool, rights: U32, ep: U32, +a: U32, +b: U32, +promo: U32, color: Bool, +k: KindOfMan) -> Bool:
  Bool.not(Bool.xor(w, color)) && target_ok(w, at(board, b)) && geometry(board, rights, w, ep, a, b, promo, k) &&
    king_safe(64n, after_piece(board, w, k, a, b, promo), w)

def result(+board: Board, +w: Bool, +rights: U32, h: Nat, +a: U32, +b: U32, +promo: U32, +k: KindOfMan) -> MoveResult:
  +zero = is_pawn(k) || Bool.not(vacant(at(board, b)))
  next_ep = choose(is_pawn(k) && advance(w, a, b, 2), ((a + b) / 2 : U32), 64)
  king_bits = choose(is_king(k), choose(w, 3, 12), 0)
  lost = (king_bits .|. rook_bit(a) .|. rook_bit(b) : U32)
  next = {Pos{after_piece(board, w, k, a, b, promo), Bool.not(w), U32.and(rights, U32.not(lost)), next_ep, next_clock(h, zero)} : Position}
  Played{Step{a, b, promo}, next, zero}

def candidate(+board: Board, +w: Bool, +rights: U32, ep: U32, h: Nat, +a: U32, +b: U32, +promo: U32, c: Cell) -> List<&2, MoveResult>:
  match c:
    case Vacant{}: []
    case Man{color, +k}:
      accept(permitted(board, w, rights, ep, a, b, promo, color, k), result(board, w, rights, h, a, b, promo, k))

def on_board(ok: Bool, +board: Board, w: Bool, rights: U32, ep: U32, h: Nat, +a: U32, b: U32, promo: U32) -> List<&2, MoveResult>:
  match ok:
    case False{}: []
    case True{}: candidate(board, w, rights, ep, h, a, b, promo, at(board, a))

def reference(p: Position, m: Move) -> List<&2, MoveResult>:
  match p m:
    case Pos{+board, w, rights, ep, h} Step{+a, +b, promo}:
      on_board((a < 64 : U32) && (b < 64 : U32), board, w, rights, ep, h, a, b, promo)
