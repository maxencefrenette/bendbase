import Base

# A proof-only snapshot of an affine array. It lets the verifier read a
# label in place, while its specification can use the same labels freely.
type Snapshot is Data:
  Item{value: U32}
  Pairing{left: Snapshot, right: Snapshot}

def restore(m: Snapshot) -> Array<U32>:
  match m:
    case Item{x}: ALeaf{x}
    case Pairing{l, r}: ANode{restore(l), restore(r)}

def Saved(-a: Array<U32>) -> Data: Sigma<&2, &2, Snapshot, m => {a == restore(m) : Array<U32>}>

def node(-l: Array<U32>, -r: Array<U32>, +x: Snapshot, +y: Snapshot, a: {l == restore(x) : Array<U32>}, b: {r == restore(y) : Array<U32>}) ->
    {ANode{l, r} == restore(Pairing{x, y}) : Array<U32>}:
  %a : {ANode{l, r} == ANode{_, restore(y)} : Array<U32>}
  %b : {ANode{l, r} == ANode{l, _} : Array<U32>}
  {==}

def pair(-l: Array<U32>, -r: Array<U32>, a: Saved(l), b: Saved(r)) -> Saved(ANode{l, r}):
  (+x, left) = a
  (+y, right) = b
  (Pairing{x, y}, node(l, r, x, y, left, right))

def image(a: Array<U32>) -> Saved(a):
  match a:
    case ALeaf{x}: (Item{x}, {==})
    case ANode{l, r}: pair(l, r, image(l), image(r))

# Accumulating the width makes every read tail recursive. Snapshots
# are erased in production but share a lookup type with packed tables.
def measure(m: Snapshot, +w: U32) -> U32:
  match m:
    case Item{_}: w
    case Pairing{l,_}: measure(l,U32.shl(w))

def size(m: Snapshot) -> U32: measure(m,1)

def doubled(+m: Snapshot, +w: U32) -> {measure(m,U32.shl(w)) == U32.shl(measure(m,w)) : U32}:
  match m:
    case Item{_}: {==}
    case Pairing{+l,_}: doubled(l,U32.shl(w))

def sized(+m: Snapshot) -> {Array.size(U32, restore(m)) == (restore(m), size(m)) : Array<U32> & U32}:
  match m:
    case Item{_}: {==}
    case Pairing{+l, +r}:
      %Equal.sym(U32,measure(l,U32.shl(1)),U32.shl(size(l)),doubled(l,1)) :
        {Array.size(U32,restore(m)) == (restore(m),_) : Array<U32> & U32}
      Equal.cong(Array<U32> & U32, Array<U32> & U32, v => Array.size.node(U32, restore(r), v),
        Array.size(U32, restore(l)), (restore(l), size(l)), sized(l))

def at(m: Snapshot, n: U32, +i: U32, low: Bool) -> U32:
  match m low:
    case Item{x} _: x
    case Pairing{l, _} True{}:
      +h = U32.shr(n)
      at(l, h, i, U32.is_lt(i, U32.shr(h)))
    case Pairing{_, r} False{}:
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      at(r, h, j, U32.is_lt(j, U32.shr(h)))

def read(+m: Snapshot, i: U32) -> U32:
  +n = size(m)
  +j = U32.and(i, U32.sub(n, 1))
  at(m, n, j, U32.is_lt(j, U32.shr(n)))

def position(+m: Snapshot, +n: U32, +i: U32, +low: Bool) ->
    {Array.get.go(U32, restore(m), n, i, low) == (restore(m), at(m, n, i, low)) : Array<U32> & U32}:
  match m low:
    case Item{_} _: {==}
    case Pairing{+l, +r} True{}:
      +h = U32.shr(n)
      +z = U32.is_lt(i, U32.shr(h))
      Equal.cong(Array<U32> & U32, Array<U32> & U32, v => Array.swap.lo(U32, restore(r), v),
        Array.get.go(U32, restore(l), h, i, z), (restore(l), at(l, h, i, z)), position(l, h, i, z))
    case Pairing{+l, +r} False{}:
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      +z = U32.is_lt(j, U32.shr(h))
      Equal.cong(Array<U32> & U32, Array<U32> & U32, v => Array.swap.hi(U32, restore(l), v),
        Array.get.go(U32, restore(r), h, j, z), (restore(r), at(r, h, j, z)), position(r, h, j, z))

def exact(+m: Snapshot, +i: U32) -> {Array.get(U32, restore(m), i) == (restore(m), read(m, i)) : Array<U32> & U32}:
  +n = size(m)
  +j = U32.and(i, U32.sub(n, 1))
  %Equal.sym(Array<U32> & U32, Array.size(U32, restore(m)), (restore(m), n), sized(m)) :
    {Array.get.at(U32, i, _) == (restore(m), read(m, i)) : Array<U32> & U32}
  position(m, n, j, U32.is_lt(j, U32.shr(n)))

def copies(+m: Snapshot) -> {Array.clone(U32, restore(m)) == (restore(m), restore(m)) : Array<U32> & Array<U32>}:
  match m:
    case Item{_}: {==}
    case Pairing{+l, +r}:
      %Equal.sym(Array<U32> & Array<U32>, Array.clone(U32, restore(l)), (restore(l), restore(l)), copies(l)) :
        {Array.clone.node(U32, _, Array.clone(U32, restore(r))) == (restore(m), restore(m)) : Array<U32> & Array<U32>}
      %Equal.sym(Array<U32> & Array<U32>, Array.clone(U32, restore(r)), (restore(r), restore(r)), copies(r)) :
        {Array.clone.node(U32, (restore(l), restore(l)), _) == (restore(m), restore(m)) : Array<U32> & Array<U32>}
      {==}
