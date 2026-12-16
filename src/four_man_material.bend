import Base
import ../laws/material.bend as Material
import ./material_class.bend as M
import ../laws/move_rules.bend as C
import ./bare_board.bend as B
import ./material_weight.bend as W

type Piece is Data:
  Queen{}
  Rook{}
  Bishop{}
  Knight{}

def number(t: Piece) -> U32:
  match t:
    case Knight{}: 1
    case Bishop{}: 2
    case Rook{}: 3
    case Queen{}: 4

type Pairing is Data:
  Together{first: Piece, second: Piece}
  Apart{first: Piece, second: Piece}

# A companion in a four-man pawn ending may itself be a pawn.
type Partner is Data:
  Officer{piece: Piece}
  Pawn{}

type PawnEnding is Data:
  LonePawn{}
  Allied{partner: Partner}
  Opposed{partner: Partner}

type Family is Data:
  Kings{}
  Three{extra: Piece}
  Four{pair: Pairing}
  Pawns{pair: PawnEnding}

# Named selectors for the family generator, in conventional material order.
def KQPvK() -> Family: Pawns{Allied{Officer{Queen{}}}}
def KRPvK() -> Family: Pawns{Allied{Officer{Rook{}}}}
def KBPvK() -> Family: Pawns{Allied{Officer{Bishop{}}}}
def KNPvK() -> Family: Pawns{Allied{Officer{Knight{}}}}
def KPPvK() -> Family: Pawns{Allied{Pawn{}}}
def KQvKP() -> Family: Pawns{Opposed{Officer{Queen{}}}}
def KRvKP() -> Family: Pawns{Opposed{Officer{Rook{}}}}
def KBvKP() -> Family: Pawns{Opposed{Officer{Bishop{}}}}
def KNvKP() -> Family: Pawns{Opposed{Officer{Knight{}}}}
def KPvKP() -> Family: Pawns{Opposed{Pawn{}}}

def kind(p: Piece) -> C.KindOfMan:
  match p:
    case Queen{}: C.Queen{}
    case Rook{}: C.Rook{}
    case Bishop{}: C.Bishop{}
    case Knight{}: C.Knight{}

def officer(k: C.KindOfMan) -> Piece:
  match k:
    case C.Queen{}: Queen{}
    case C.Rook{}: Rook{}
    case C.Bishop{}: Bishop{}
    case _: Knight{}

def piece_id(piece: Piece) -> U32:
  match piece:
    case Queen{}: 0
    case Rook{}: 1
    case Bishop{}: 2
    case Knight{}: 3

def distribution(together: Bool, a: Piece, b: Piece) -> Pairing:
  match together:
    case True{}: Together{a, b}
    case False{}: Apart{a, b}

def oriented(swap: Bool, allied: Bool, x: Piece, y: Piece) -> Pairing:
  match swap:
    case False{}: distribution(allied, x, y)
    case True{}: distribution(allied, y, x)

def pairing(allied: Bool, +x: Piece, +y: Piece) -> Pairing:
  oriented(U32.is_lt(piece_id(y), piece_id(x)), allied, x, y)

def one(p: Piece) -> Material.Army:
  Material.add(kind(p), B.empty_army())

def single_material(p: Piece) -> M.Class:
  M.Versus{one(p), B.empty_army()}

def material(pair: Pairing) -> M.Class:
  match pair:
    case Together{a, b}: M.Versus{Material.add(kind(a), one(b)), B.empty_army()}
    case Apart{a, b}: M.Versus{one(a), one(b)}

def companion(p: Partner) -> C.KindOfMan:
  match p:
    case Officer{x}: kind(x)
    case Pawn{}: C.Pawn{}

def pawn_material(pair: PawnEnding) -> M.Class:
  match pair:
    case LonePawn{}: M.Versus{Material.add(C.Pawn{}, B.empty_army()), B.empty_army()}
    case Allied{x}: M.Versus{Material.add(companion(x), Material.add(C.Pawn{}, B.empty_army())), B.empty_army()}
    case Opposed{x}: M.Versus{Material.add(companion(x), B.empty_army()), Material.add(C.Pawn{}, B.empty_army())}

def domain(f: Family) -> M.Class:
  match f:
    case Kings{}: B.material()
    case Three{x}: single_material(x)
    case Four{pair}: material(pair)
    case Pawns{pair}: pawn_material(pair)

def Playable(material: M.Class, p: C.Position) -> Type:
  match p:
    case C.Pos{+board, white, _, _, _}:
      {M.class_of(board) == material : M.Class} &
      {Material.admissible(board, white) == True{} : Bool}

def weight(+p: Piece) -> {W.kind(kind(p)) == 1n : Nat}:
  match p:
    case Queen{}: {==}
    case Rook{}: {==}
    case Bishop{}: {==}
    case Knight{}: {==}

def singleton(+p: Piece) -> {W.side(one(p)) == 1n : Nat}:
  match p:
    case Queen{}: {==}
    case Rook{}: {==}
    case Bishop{}: {==}
    case Knight{}: {==}

def two(+pair: Pairing) -> {W.total(material(pair)) == 2n : Nat}:
  match pair:
    case Together{+a, +b}:
      %Equal.sym(Nat, W.side(Material.add(kind(a), one(b))), Nat.add(W.kind(kind(a)), W.side(one(b))), W.raised(kind(a), one(b))) :
        {Nat.add(_, 0n) == 2n : Nat}
      %Equal.sym(Nat, W.kind(kind(a)), 1n, weight(a)) : {Nat.add(Nat.add(_, W.side(one(b))), 0n) == 2n : Nat}
      %Equal.sym(Nat, W.side(one(b)), 1n, singleton(b)) : {Nat.add(1n+_, 0n) == 2n : Nat}
      {==}
    case Apart{+a, +b}:
      %Equal.sym(Nat, W.side(one(a)), 1n, singleton(a)) : {Nat.add(_, W.side(one(b))) == 2n : Nat}
      %Equal.sym(Nat, W.side(one(b)), 1n, singleton(b)) : {1n+_ == 2n : Nat}
      {==}

def three_weight(+x: Piece) -> {W.total(single_material(x)) == 1n : Nat}:
  Equal.trans(Nat, Nat.add(W.side(one(x)), 0n), W.side(one(x)), 1n, W.zero_right(W.side(one(x))), singleton(x))

def same(actual: M.Class, expected: M.Class) -> Bool:
  match actual expected:
    case M.Versus{a, b} M.Versus{x, y}: Cmp.is_eq(M.order(a, x)) && Cmp.is_eq(M.order(b, y))

def cmp_self(+n: Nat) -> {Nat.cmp(n, n) == EQ{} : Cmp}:
  match n:
    case 0n: {==}
    case 1n++p: cmp_self(p)

def ranks_self(+xs: List<&2, Nat>) -> {M.compare_ranks(xs, xs) == EQ{} : Cmp}:
  match xs:
    case Nil{}: {==}
    case +n <> +tail:
      %Equal.sym(Cmp, Nat.cmp(n, n), EQ{}, cmp_self(n)) : {M.then_cmp(_, M.compare_ranks(tail, tail)) == EQ{} : Cmp}
      ranks_self(tail)

def reflexive(+c: M.Class) -> {same(c, c) == True{} : Bool}:
  match c:
    case M.Versus{+a, +b}:
      %Equal.sym(Cmp, M.order(a, a), EQ{}, ranks_self(M.ranks(a))) : {Cmp.is_eq(_) && Cmp.is_eq(M.order(b, b)) == True{} : Bool}
      Equal.cong(Cmp, Bool, Cmp.is_eq, M.order(b, b), EQ{}, ranks_self(M.ranks(b)))

def has_rook(pair: Pairing) -> Bool:
  match pair:
    case Together{Rook{}, _}: True{}
    case Together{_, Rook{}}: True{}
    case Apart{Rook{}, _}: True{}
    case Apart{_, Rook{}}: True{}
    case _: False{}
