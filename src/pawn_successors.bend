import Base
import ./pawn_schedule.bend as Plan
import ../laws/move_rules.bend as C
import ./pawn_cache.bend as B
import ./pawn_index.bend as I
import ./four_man_material.bend as M
import ./table_address.bend as A

# A pawn plane fixes the source of each push, so the directory entries
# for the common resets can be located before building any vertices.
def Keys() -> Data: List<&2, A.Key>

def advance(+w: Bool, +a: U32) -> U32: C.choose(w, U32.add(a, 8), U32.sub(a, 8))

def promotions(xs: List<&2, M.Piece>, +w: Bool, +b: U32, +other: I.Men, tail: Keys) -> Keys:
  match xs:
    case Nil{}: tail
    case x <> more:
      B.ordinary_key(I.add(w, b, M.kind(x), other), 64) <> promotions(more, w, b, other, tail)

def land(last: Bool, w: Bool, b: U32, other: I.Men, tail: Keys) -> Keys:
  match last:
    case True{}: promotions(Plan.officers(), w, b, other, tail)
    case False{}: B.ordinary_key(I.add(w, b, C.Pawn{}, other), 64) <> tail

def double(on: Bool, +w: Bool, +b: U32, other: I.Men, tail: Keys) -> Keys:
  match on:
    case False{}: tail
    case True{}: B.ordinary_key(I.add(w, advance(w, b), C.Pawn{}, other), b) <> tail

def push(+w: Bool, +a: U32, +other: I.Men, tail: Keys) -> Keys:
  +b = advance(w, a)
  promotion = U32.is_eq(C.rank(b), C.choose(w, 7, 0))
  home = U32.is_eq(C.rank(a), C.choose(w, 1, 6))
  land(promotion, w, b, other, double(home, w, b, other, tail))

# A king capture in a two-pawn ending leaves one of the original pawns.
# A pawn capture instead moves the survivor to the other pawn's square.
def take(on: Bool, w: Bool, b: U32, tail: Keys) -> Keys:
  match on:
    case False{}: tail
    case True{}: B.slice_key(I.Solo{w, b}, 64) <> tail

def captures(+w: Bool, +a: U32, +v: Bool, +b: U32, tail: Keys) -> Keys:
  takes = Bool.xor(w, v) && C.attacks_from([], w, C.Pawn{}, a, b)
  B.slice_key(I.Solo{w, a}, 64) <> take(takes, w, b, tail)

def pair(+w: Bool, +a: U32, +v: Bool, +b: U32) -> Keys:
  rest = captures(w, a, v, b, captures(v, b, w, a, []))
  push(w, a, I.One{v, b, C.Pawn{}}, push(v, b, I.One{w, a, C.Pawn{}}, rest))

# A pawn taking the last officer on its promotion square can leave
# any of the four officer types. Otherwise only the original officer
# or the original pawn can survive a capture.
def singles(xs: List<&2,M.Piece>, tail: Keys) -> Keys:
  match xs:
    case Nil{}: tail
    case p <> more: B.single_key(p) <> singles(more,tail)

def survivors(promote: Bool, piece: M.Piece, tail: Keys) -> Keys:
  match promote:
    case True{}: singles(Plan.officers(),tail)
    case False{}: B.single_key(piece) <> tail

# For allied pawns, put the more advanced one first, as in pawn_win.
def keys(s: I.Layout) -> Keys:
  match s:
    case I.Solo{w, a}: push(w, a, I.Empty{}, [])
    case I.WithPiece{+w, +a, +v, +piece}:
      promote = Bool.xor(w,v) && U32.is_eq(C.rank(a),C.choose(w,6,1))
      rest = survivors(promote,piece,[B.slice_key(I.Solo{w,a},64)])
      push(w, a, I.One{v, 0, M.kind(piece)}, rest)
    case I.WithPawn{True{}, a, True{}, b}: pair(True{}, b, True{}, a)
    case I.WithPawn{w, a, v, b}: pair(w, a, v, b)

def remember(k: A.Key, hit: Maybe<&2, B.Entry>, stock: B.Stock) -> B.Stock:
  match hit:
    case None{}: stock
    case Some{e}: B.Cached{A.low(k), e, stock}

def recorded(+k: A.Key, +hit: Maybe<&2, B.Entry>, +stock: B.Stock, valid: B.Found(hit), sound: B.Sound(stock)) ->
    B.Sound(remember(k, hit, stock)):
  match hit:
    case None{}: sound
    case Some{_}: (valid, sound)

def select(hit: Maybe<&2, B.Entry>, lower: B.Book, k: A.Key) -> Maybe<&2, B.Entry>:
  match hit:
    case Some{e}: Some{e}
    case None{}: B.find(lower, k)

def selected(+hit: Maybe<&2, B.Entry>, +lower: B.Book, +k: A.Key, valid: B.Found(hit), good: B.Good(lower)) ->
    B.Found(select(hit, lower, k)):
  match hit:
    case Some{_}: valid
    case None{}: B.found(lower, k, good)

def prepare(xs: Keys, +lower: B.Book, +current: B.Book) -> B.Stock:
  match xs:
    case Nil{}: B.Stock{lower, current}
    case +k <> more:
      remember(k, select(B.find(current, k), lower, k), prepare(more, lower, current))

def prepared(+xs: Keys, +lower: B.Book, +current: B.Book, +base: B.Good(lower), +good: B.Good(current)) ->
    B.Sound(prepare(xs, lower, current)):
  match xs:
    case Nil{}: (base, good)
    case +k <> +more:
      +hit = B.find(current, k)
      recorded(k, select(hit, lower, k), prepare(more, lower, current),
        selected(hit, lower, k, B.found(current, k, good), base), prepared(more, lower, current, base, good))
