import Base
import ./king_safety.bend as K
import ./kvk_move.bend as Move
import ./bit_laws.bend as Bits
import ./wdl_trie.bend as T
import ./table_address.bend as A

# Each recursive step in the trie consumes the lowest bit. Shifting a
# whole address up one and supplying a new low bit commutes with that walk.
def words(+x: U32, +y: U32, +z: U32, +a: U32, +b: U32, +c: U32,
          lo: {x == a : U32}, hi: {y == b : U32}, top: {z == c : U32}) ->
    {A.Words{x, y, z} == A.Words{a, b, c} : A.Key}:
  %lo : {A.Words{x, y, z} == A.Words{_, b, c} : A.Key}
  %hi : {A.Words{x, y, z} == A.Words{x, _, c} : A.Key}
  %top : {A.Words{x, y, z} == A.Words{x, y, _} : A.Key}
  {==}

def assoc(+p: A.Key, +q: A.Key, +r: A.Key) ->
    {A.combine(A.combine(p, q), r) == A.combine(p, A.combine(q, r)) : A.Key}:
  match p q r:
    case A.Words{+x, +y, +z} A.Words{+a, +b, +c} A.Words{+l, +m, +n}:
      words(U32.or(U32.or(x, a), l), U32.or(U32.or(y, b), m), U32.or(U32.or(z, c), n),
        U32.or(x, U32.or(a, l)), U32.or(y, U32.or(b, m)), U32.or(z, U32.or(c, n)),
        Bits.combined(x, a, l), Bits.combined(y, b, m), Bits.combined(z, c, n))

def shift(x: U32, y: U32) -> U32:
  U32.or(U32.shl(y), U32.shrn(x, 31n))

def shifted(+x: U32, +y: U32, +a: U32, +b: U32) ->
    {shift(U32.or(x, a), U32.or(y, b)) == U32.or(shift(x, y), shift(a, b)) : U32}:
  %Equal.sym(U32, U32.shl(U32.or(y, b)), U32.or(U32.shl(y), U32.shl(b)), Bits.shl_or(y, b)) :
    {U32.or(_, U32.shrn(U32.or(x, a), 31n)) == U32.or(shift(x, y), shift(a, b)) : U32}
  %Equal.sym(U32, U32.shrn(U32.or(x, a), 31n), U32.or(U32.shrn(x, 31n), U32.shrn(a, 31n)), Bits.shrn_or(31n, x, a)) :
    {U32.or(U32.or(U32.shl(y), U32.shl(b)), _) == U32.or(shift(x, y), shift(a, b)) : U32}
  Bits.cross(U32.shl(y), U32.shl(b), U32.shrn(x, 31n), U32.shrn(a, 31n))

def distribute(+p: A.Key, +q: A.Key) ->
    {A.double(A.combine(p, q)) == A.combine(A.double(p), A.double(q)) : A.Key}:
  match p q:
    case A.Words{+x, +y, +z} A.Words{+a, +b, +c}:
      words(U32.shl(U32.or(x, a)), shift(U32.or(x, a), U32.or(y, b)), shift(U32.or(y, b), U32.or(z, c)),
        U32.or(U32.shl(x), U32.shl(a)), U32.or(shift(x, y), shift(a, b)), U32.or(shift(y, z), shift(b, c)),
        Bits.shl_or(x, a), shifted(x, y, a, b), shifted(y, z, b, c))

def prepend(+base: A.Key, p: A.Key) -> A.Key:
  A.combine(base, A.double(p))

def pushed(+h: Bool, +bit: A.Key, +base: A.Key, +p: A.Key) ->
    {T.next_prefix(h, A.double(bit), prepend(base, p)) == prepend(base, T.next_prefix(h, bit, p)) : A.Key}:
  match h:
    case False{}: {==}
    case True{}:
      %Equal.sym(A.Key, A.double(A.combine(p, bit)), A.combine(A.double(p), A.double(bit)), distribute(p, bit)) :
        {A.combine(prepend(base, p), A.double(bit)) == A.combine(base, _) : A.Key}
      assoc(base, A.double(p), A.double(bit))

def lifted(+n: Nat, +bit: A.Key, +base: A.Key, +p: A.Key, +k: A.Key) ->
    {T.address(n, A.double(bit), prepend(base, p), k) == prepend(base, T.address(n, bit, p, k)) : A.Key}:
  match n:
    case 0n: {==}
    case 1n++j:
      +h = A.odd(k)
      +next = T.next_prefix(h, bit, p)
      %Equal.sym(A.Key, T.next_prefix(h, A.double(bit), prepend(base, p)), prepend(base, next), pushed(h, bit, base, p)) :
        {T.address(j, A.double(A.double(bit)), _, A.half(k)) == prepend(base, T.address(n, bit, p, k)) : A.Key}
      lifted(j, A.double(bit), base, next, A.half(k))

def initial(n: Nat, k: U32) -> A.Key: T.address(n, A.one(), A.zero(), A.small(k))

def low(b: Bool) -> A.Key: A.small(Bits.single(b))

def start(+b: Bool) -> {T.next_prefix(b, A.one(), A.zero()) == prepend(low(b), A.zero()) : A.Key}:
  match b:
    case False{}: {==}
    case True{}: {==}

def step(+n: Nat, +k: U32) ->
    {initial(1n+n, k) == prepend(low(Bits.first(k)), initial(n, U32.shr(k))) : A.Key}:
  +b = Bits.first(k)
  %Equal.sym(Bool, A.odd(A.small(k)), b, Bits.odd(k)) :
    {T.address(n, A.double(A.one()), T.next_prefix(_, A.one(), A.zero()), A.small(U32.shr(k))) == prepend(low(b), initial(n, U32.shr(k))) : A.Key}
  %Equal.sym(A.Key, T.next_prefix(b, A.one(), A.zero()), prepend(low(b), A.zero()), start(b)) :
    {T.address(n, A.double(A.one()), _, A.small(U32.shr(k))) == prepend(low(b), initial(n, U32.shr(k))) : A.Key}
  lifted(n, A.one(), low(b), A.zero(), A.small(U32.shr(k)))

def carry(+m: U32, +k: U32, none: {U32.shrn(m, 31n) == 0 : U32}) ->
    {U32.shrn(U32.and(m, k), 31n) == 0 : U32}:
  +x = U32.shrn(m, 31n)
  +y = U32.shrn(k, 31n)
  %Equal.sym(U32, U32.shrn(U32.and(m, k), 31n), U32.and(x, y), Bits.shrn_and(31n, m, k)) : {_ == 0 : U32}
  %Equal.sym(U32, x, 0, none) : {U32.and(_, y) == 0 : U32}
  Bits.masked_zero(y)

def small(+b: Bool, +v: U32, none: {U32.shrn(v, 31n) == 0 : U32}) ->
    {prepend(low(b), A.small(v)) == A.small(Bits.insert(b, v)) : A.Key}:
  %Equal.sym(U32, U32.shrn(v, 31n), 0, none) :
    {A.combine(low(b), A.Words{U32.shl(v), U32.or(0, _), 0}) == A.small(Bits.insert(b, v)) : A.Key}
  Equal.cong(U32, A.Key, x => A.small(x), U32.or(Bits.single(b), U32.shl(v)), Bits.insert(b, v), Bits.pushed(b, v))

def masked(+m: U32, +k: U32, none: {U32.shrn(m, 31n) == 0 : U32}) ->
    {prepend(low(Bits.first(k)), A.small(U32.and(m, U32.shr(k)))) == A.small(U32.and(Bits.insert(True{}, m), k)) : A.Key}:
  %Bits.masked(m, k) : {prepend(low(Bits.first(k)), A.small(U32.and(m, U32.shr(k)))) == A.small(_) : A.Key}
  small(Bits.first(k), U32.and(m, U32.shr(k)), carry(m, U32.shr(k), none))

def mask(n: Nat) -> U32:
  match n:
    case 0n: 0
    case 1n+j: Bits.insert(True{}, mask(j))

# For a concrete width these side conditions are discharged by reduction.
def fits(n: Nat) -> Bool:
  match n:
    case 0n: True{}
    case 1n++j: U32.is_eq(U32.shrn(mask(j), 31n), 0) && fits(j)

def exact(+n: Nat, +k: U32, +size: {fits(n) == True{} : Bool}) ->
    {initial(n, k) == A.small(U32.and(mask(n), k)) : A.Key}:
  match n:
    case 0n:
      %Equal.sym(U32, U32.and(0, k), 0, Bits.masked_zero(k)) : {A.zero() == A.small(_) : A.Key}
      {==}
    case 1n++j:
      +m = mask(j)
      +v = U32.shrn(m, 31n)
      +ok = U32.is_eq(v, 0)
      +u = U32.shr(k)
      +b = low(Bits.first(k))
      %Equal.sym(A.Key, initial(n, k), prepend(b, initial(j, u)), step(j, k)) : {_ == A.small(U32.and(mask(n), k)) : A.Key}
      %Equal.sym(A.Key, initial(j, u), A.small(U32.and(m, u)), exact(j, u, K.and_right(ok, fits(j), size))) :
        {prepend(b, _) == A.small(U32.and(mask(n), k)) : A.Key}
      masked(m, k, Move.eq_u32(v, 0, K.and_left(ok, fits(j), size)))
