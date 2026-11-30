import Base
import ../laws/material.bend as M
import ../laws/move_rules.bend as C
import ./three_man_material.bend as X
import ./bare_board.bend as B
import ./material_weight.bend as W

type Piece is Data:
  Queen{}
  Rook{}
  Bishop{}
  Knight{}

type Pairing is Data:
  Together{first: Piece, second: Piece}
  Apart{first: Piece, second: Piece}

# A four-man pawn ending has one pawn and one companion, which may also be a pawn.
type Partner is Data:
  Officer{piece: Piece}
  Pawn{}

type PawnPair is Data:
  Allied{partner: Partner}
  Opposed{partner: Partner}

type Family is Data:
  Kings{}
  Three{extra: X.Extra}
  Four{pair: Pairing}
  PawnFour{pair: PawnPair}

# Named selectors for the family generator, in conventional material order.
def KQPvK() -> Family: PawnFour{Allied{Officer{Queen{}}}}
def KRPvK() -> Family: PawnFour{Allied{Officer{Rook{}}}}
def KBPvK() -> Family: PawnFour{Allied{Officer{Bishop{}}}}
def KNPvK() -> Family: PawnFour{Allied{Officer{Knight{}}}}
def KPPvK() -> Family: PawnFour{Allied{Pawn{}}}
def KQvKP() -> Family: PawnFour{Opposed{Officer{Queen{}}}}
def KRvKP() -> Family: PawnFour{Opposed{Officer{Rook{}}}}
def KBvKP() -> Family: PawnFour{Opposed{Officer{Bishop{}}}}
def KNvKP() -> Family: PawnFour{Opposed{Officer{Knight{}}}}
def KPvKP() -> Family: PawnFour{Opposed{Pawn{}}}

def kind(p: Piece) -> C.KindOfMan:
  match p:
    case Queen{}: C.Queen{}
    case Rook{}: C.Rook{}
    case Bishop{}: C.Bishop{}
    case Knight{}: C.Knight{}

def family(m: M.Supported) -> Family:
  match m:
    case M.KvK{}: Kings{}
    case M.KQvK{}: Three{X.Queen{}}
    case M.KBvK{}: Three{X.Bishop{}}
    case M.KNvK{}: Three{X.Knight{}}
    case M.KQQvK{}: Four{Together{Queen{}, Queen{}}}
    case M.KQRvK{}: Four{Together{Queen{}, Rook{}}}
    case M.KQBvK{}: Four{Together{Queen{}, Bishop{}}}
    case M.KQNvK{}: Four{Together{Queen{}, Knight{}}}
    case M.KRRvK{}: Four{Together{Rook{}, Rook{}}}
    case M.KRBvK{}: Four{Together{Rook{}, Bishop{}}}
    case M.KRNvK{}: Four{Together{Rook{}, Knight{}}}
    case M.KBBvK{}: Four{Together{Bishop{}, Bishop{}}}
    case M.KBNvK{}: Four{Together{Bishop{}, Knight{}}}
    case M.KNNvK{}: Four{Together{Knight{}, Knight{}}}
    case M.KQvKQ{}: Four{Apart{Queen{}, Queen{}}}
    case M.KQvKR{}: Four{Apart{Queen{}, Rook{}}}
    case M.KQvKB{}: Four{Apart{Queen{}, Bishop{}}}
    case M.KQvKN{}: Four{Apart{Queen{}, Knight{}}}
    case M.KRvKR{}: Four{Apart{Rook{}, Rook{}}}
    case M.KRvKB{}: Four{Apart{Rook{}, Bishop{}}}
    case M.KRvKN{}: Four{Apart{Rook{}, Knight{}}}
    case M.KBvKB{}: Four{Apart{Bishop{}, Bishop{}}}
    case M.KBvKN{}: Four{Apart{Bishop{}, Knight{}}}
    case M.KNvKN{}: Four{Apart{Knight{}, Knight{}}}
    case M.KQPvK{}: KQPvK()
    case M.KRPvK{}: KRPvK()
    case M.KBPvK{}: KBPvK()
    case M.KNPvK{}: KNPvK()
    case M.KPPvK{}: KPPvK()
    case M.KQvKP{}: KQvKP()
    case M.KRvKP{}: KRvKP()
    case M.KBvKP{}: KBvKP()
    case M.KNvKP{}: KNvKP()
    case M.KPvKP{}: KPvKP()

def one(p: Piece) -> M.Side:
  M.add(kind(p), B.empty_army())

def material(pair: Pairing) -> M.Class:
  match pair:
    case Together{a, b}: M.Versus{M.add(kind(a), one(b)), B.empty_army()}
    case Apart{a, b}: M.Versus{one(a), one(b)}

def companion(p: Partner) -> C.KindOfMan:
  match p:
    case Officer{x}: kind(x)
    case Pawn{}: C.Pawn{}

def pawn_material(pair: PawnPair) -> M.Class:
  match pair:
    case Allied{x}: M.Versus{M.add(companion(x), M.add(C.Pawn{}, B.empty_army())), B.empty_army()}
    case Opposed{x}: M.Versus{M.add(companion(x), B.empty_army()), M.add(C.Pawn{}, B.empty_army())}

def domain(f: Family) -> M.Class:
  match f:
    case Kings{}: B.material()
    case Three{x}: X.material(x)
    case Four{pair}: material(pair)
    case PawnFour{pair}: pawn_material(pair)

def classified(+m: M.Supported) -> {M.class_for(m) == domain(family(m)) : M.Class}:
  match m:
    case M.KvK{}: {==}
    case M.KQvK{}: {==}
    case M.KBvK{}: {==}
    case M.KNvK{}: {==}
    case M.KQQvK{}: {==}
    case M.KQRvK{}: {==}
    case M.KQBvK{}: {==}
    case M.KQNvK{}: {==}
    case M.KRRvK{}: {==}
    case M.KRBvK{}: {==}
    case M.KRNvK{}: {==}
    case M.KBBvK{}: {==}
    case M.KBNvK{}: {==}
    case M.KNNvK{}: {==}
    case M.KQvKQ{}: {==}
    case M.KQvKR{}: {==}
    case M.KQvKB{}: {==}
    case M.KQvKN{}: {==}
    case M.KRvKR{}: {==}
    case M.KRvKB{}: {==}
    case M.KRvKN{}: {==}
    case M.KBvKB{}: {==}
    case M.KBvKN{}: {==}
    case M.KNvKN{}: {==}
    case M.KQPvK{}: {==}
    case M.KRPvK{}: {==}
    case M.KBPvK{}: {==}
    case M.KNPvK{}: {==}
    case M.KPPvK{}: {==}
    case M.KQvKP{}: {==}
    case M.KRvKP{}: {==}
    case M.KBvKP{}: {==}
    case M.KNvKP{}: {==}
    case M.KPvKP{}: {==}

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
      %Equal.sym(Nat, W.side(M.add(kind(a), one(b))), Nat.add(W.kind(kind(a)), W.side(one(b))), W.raised(kind(a), one(b))) :
        {Nat.add(_, 0n) == 2n : Nat}
      %Equal.sym(Nat, W.kind(kind(a)), 1n, weight(a)) : {Nat.add(Nat.add(_, W.side(one(b))), 0n) == 2n : Nat}
      %Equal.sym(Nat, W.side(one(b)), 1n, singleton(b)) : {Nat.add(1n+_, 0n) == 2n : Nat}
      {==}
    case Apart{+a, +b}:
      %Equal.sym(Nat, W.side(one(a)), 1n, singleton(a)) : {Nat.add(_, W.side(one(b))) == 2n : Nat}
      %Equal.sym(Nat, W.side(one(b)), 1n, singleton(b)) : {1n+_ == 2n : Nat}
      {==}

def three_weight(+x: X.Extra) -> {W.total(X.material(x)) == 1n : Nat}:
  match x:
    case X.Queen{}: {==}
    case X.Bishop{}: {==}
    case X.Knight{}: {==}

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
