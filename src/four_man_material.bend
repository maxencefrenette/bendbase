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

type Family is Data:
  Kings{}
  Three{extra: X.Extra}
  Four{pair: Pairing}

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

def one(p: Piece) -> M.Side:
  M.add(kind(p), B.empty_army())

def material(pair: Pairing) -> M.Class:
  match pair:
    case Together{a, b}: M.Versus{M.add(kind(a), one(b)), B.empty_army()}
    case Apart{a, b}: M.Versus{one(a), one(b)}

def domain(f: Family) -> M.Class:
  match f:
    case Kings{}: B.material()
    case Three{x}: X.material(x)
    case Four{pair}: material(pair)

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
