import Base
import ./wave_seal.bend as S
import ./table_address.bend as Key

# Run a block of leaves without allocating recursive continuations.
# Unrolling preserves the same order and the same conjunction tree.
def Leaf(-X: Data) -> Type: X -> @+k:Key.Key -> Array<U32> -> S.Test

def one(~X: Data, ~visit: Leaf(X), bit: Key.Key, k: Key.Key, x: X, state: S.State) -> S.Test:
  (a,prev) = state
  S.apply(prev,visit(x,k,a))

def two(~X: Data, ~visit: Leaf(X), +bit: Key.Key, +k: Key.Key, +x: X, state: S.State) -> S.Test:
  (a,prev) = state
  +b = Key.double(bit)
  l = one(~X,~visit,b,k,x,(a,None{}))
  S.apply(prev,one(~X,~visit,b,Key.combine(k,bit),x,S.left(l)))

def four(~X: Data, ~visit: Leaf(X), +bit: Key.Key, +k: Key.Key, +x: X, state: S.State) -> S.Test:
  (a,prev) = state
  +b = Key.double(bit)
  l = two(~X,~visit,b,k,x,(a,None{}))
  S.apply(prev,two(~X,~visit,b,Key.combine(k,bit),x,S.left(l)))

def eight(~X: Data, ~visit: Leaf(X), +bit: Key.Key, +k: Key.Key, +x: X, state: S.State) -> S.Test:
  (a,prev) = state
  +b = Key.double(bit)
  l = four(~X,~visit,b,k,x,(a,None{}))
  S.apply(prev,four(~X,~visit,b,Key.combine(k,bit),x,S.left(l)))

def sixteen(~X: Data, ~visit: Leaf(X), +bit: Key.Key, +k: Key.Key, +x: X, state: S.State) -> S.Test:
  (a,prev) = state
  +b = Key.double(bit)
  l = eight(~X,~visit,b,k,x,(a,None{}))
  S.apply(prev,eight(~X,~visit,b,Key.combine(k,bit),x,S.left(l)))

def thirty_two(~X: Data, ~visit: Leaf(X), +bit: Key.Key, +k: Key.Key, +x: X, state: S.State) -> S.Test:
  (a,prev) = state
  +b = Key.double(bit)
  l = sixteen(~X,~visit,b,k,x,(a,None{}))
  S.apply(prev,sixteen(~X,~visit,b,Key.combine(k,bit),x,S.left(l)))

def sixty_four(~X: Data, ~visit: Leaf(X), +bit: Key.Key, +k: Key.Key, +x: X, state: S.State) -> S.Test:
  (a,prev) = state
  +b = Key.double(bit)
  l = thirty_two(~X,~visit,b,k,x,(a,None{}))
  S.apply(prev,thirty_two(~X,~visit,b,Key.combine(k,bit),x,S.left(l)))

def block128(~X: Data, ~visit: Leaf(X), +bit: Key.Key, +k: Key.Key, +x: X, state: S.State) -> S.Test:
  (a,prev) = state
  +b = Key.double(bit)
  l = sixty_four(~X,~visit,b,k,x,(a,None{}))
  S.apply(prev,sixty_four(~X,~visit,b,Key.combine(k,bit),x,S.left(l)))

def block256(~X: Data, ~visit: Leaf(X), +bit: Key.Key, +k: Key.Key, +x: X, state: S.State) -> S.Test:
  (a,prev) = state
  +b = Key.double(bit)
  l = block128(~X,~visit,b,k,x,(a,None{}))
  S.apply(prev,block128(~X,~visit,b,Key.combine(k,bit),x,S.left(l)))

def block512(~X: Data, ~visit: Leaf(X), +bit: Key.Key, +k: Key.Key, +x: X, state: S.State) -> S.Test:
  (a,prev) = state
  +b = Key.double(bit)
  l = block256(~X,~visit,b,k,x,(a,None{}))
  S.apply(prev,block256(~X,~visit,b,Key.combine(k,bit),x,S.left(l)))

def block1024(~X: Data, ~visit: Leaf(X), +bit: Key.Key, +k: Key.Key, +x: X, state: S.State) -> S.Test:
  (a,prev) = state
  +b = Key.double(bit)
  l = block512(~X,~visit,b,k,x,(a,None{}))
  S.apply(prev,block512(~X,~visit,b,Key.combine(k,bit),x,S.left(l)))

def walk(~X: Data, ~visit: Leaf(X), n: Nat, +bit: Key.Key, +k: Key.Key, +x: X, state: S.State) -> S.Test:
  match n:
    case 0n: one(~X,~visit,bit,k,x,state)
    case 1n: two(~X,~visit,bit,k,x,state)
    case 2n: four(~X,~visit,bit,k,x,state)
    case 3n: eight(~X,~visit,bit,k,x,state)
    case 4n: sixteen(~X,~visit,bit,k,x,state)
    case 5n: thirty_two(~X,~visit,bit,k,x,state)
    case 6n: sixty_four(~X,~visit,bit,k,x,state)
    case 7n: block128(~X,~visit,bit,k,x,state)
    case 8n: block256(~X,~visit,bit,k,x,state)
    case 9n: block512(~X,~visit,bit,k,x,state)
    case 10n: block1024(~X,~visit,bit,k,x,state)
    case 11n++j:
      (a,prev) = state
      +b = Key.double(bit)
      l = walk(~X,~visit,10n+j,b,k,x,(a,None{}))
      S.apply(prev,walk(~X,~visit,10n+j,b,Key.combine(k,bit),x,S.left(l)))

def split(~X: Data, ~visit: Leaf(X), +j: Nat, +bit: Key.Key, +k: Key.Key, +x: X, -a: Array<U32>, +prev: Maybe<&2,Bool>) ->
    {walk(~X,~visit,1n+j,bit,k,x,(a,prev)) ==
     S.apply(prev,walk(~X,~visit,j,Key.double(bit),Key.combine(k,bit),x,
       S.left(walk(~X,~visit,j,Key.double(bit),k,x,(a,None{}))))) : S.Test}:
  match j:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n: {==}
    case 10n+_: {==}
