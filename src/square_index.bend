import Base

# A board update uses the natural index of a square. Two squares with
# the same index agree bit for bit, including the low bit.
def low(i: Nat) -> Bool:
  match i:
    case 0n: False{}
    case 1n+0n: True{}
    case 2n+j: low(j)

def half(i: Nat) -> Nat:
  match i:
    case 0n: 0n
    case 1n+0n: 0n
    case 2n+j: 1n+half(j)

def join(b: Bool, i: Nat) -> Nat:
  match b:
    case False{}: Nat.double(i)
    case True{}: 1n+Nat.double(i)

def bit(+b: Bool, +i: Nat) -> {low(join(b, i)) == b : Bool}:
  match b i:
    case False{} 0n: {==}
    case True{} 0n: {==}
    case False{} 1n++j: bit(b, j)
    case True{} 1n++j: bit(b, j)

def shorter(+b: Bool, +i: Nat) -> {half(join(b, i)) == i : Nat}:
  match b i:
    case False{} 0n: {==}
    case True{} 0n: {==}
    case False{} 1n++j: Equal.cong(Nat, Nat, n => 1n+n, half(join(b, j)), j, shorter(b, j))
    case True{} 1n++j: Equal.cong(Nat, Nat, n => 1n+n, half(join(b, j)), j, shorter(b, j))

def unpack(n: Nat, +i: Nat) -> Word(n):
  match n:
    case 0n: WNil{}
    case 1n+j: WCon{low(i), unpack(j, half(i))}

def cons(+n: Nat, +b: Bool, +w: Word(n), ok: {unpack(n, Word.to_nat(n, w)) == w : Word(n)}) ->
    {unpack(1n+n, join(b, Word.to_nat(n, w))) == WCon{b, w} : Word(1n+n)}:
  +i = Word.to_nat(n, w)
  %Equal.sym(Bool, low(join(b, i)), b, bit(b, i)) : {WCon{_, unpack(n, half(join(b, i)))} == WCon{b, w} : Word(1n+n)}
  %Equal.sym(Nat, half(join(b, i)), i, shorter(b, i)) : {WCon{b, unpack(n, _)} == WCon{b, w} : Word(1n+n)}
  Equal.cong(Word(n), Word(1n+n), x => WCon{b, x}, unpack(n, i), w, ok)

def recover(+n: Nat, +w: Word(n)) -> {unpack(n, Word.to_nat(n, w)) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n++j:
      match w:
        case WCon{False{}, +t}: cons(j, False{}, t, recover(j, t))
        case WCon{True{}, +t}: cons(j, True{}, t, recover(j, t))

def same(+a: U32, +b: U32, eq: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      %recover(32n, x) : {U32{_} == b : U32}
      %recover(32n, y) : {U32{unpack(32n, U32.to_nat(a))} == U32{_} : U32}
      Equal.cong(Nat, U32, i => U32{unpack(32n, i)}, U32.to_nat(a), U32.to_nat(b), eq)
