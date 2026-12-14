import Base
import ./table_address.bend as Addr
import ../laws/laws.bend as L

# A constant subtree represents every address below it with a single WDL.
type Table is Data:
  Uniform{v: L.WDL}
  Fork{lo: Table, hi: Table}
  Packed{levels_below: Nat, codes: U32}

def equal(+a: L.WDL, +b: L.WDL) -> Maybe<&2, {a == b : L.WDL}>:
  match a b:
    case L.Win{} L.Win{}: Some{{==}}
    case L.Draw{} L.Draw{}: Some{{==}}
    case L.Loss{} L.Loss{}: Some{{==}}
    case _ _: None{}

def merge(+v: L.WDL, +w: L.WDL, eq: Maybe<&2, {v == w : L.WDL}>) -> Table:
  match eq:
    case None{}: Fork{Uniform{v}, Uniform{w}}
    case Some{_}: Uniform{v}

def join(a: Table, b: Table) -> Table:
  match a b:
    case Uniform{+v} Uniform{+w}: merge(v, w, equal(v, w))
    case _ _: Fork{a, b}

# A packed leaf holds up to sixteen two-bit scores in depth-first order.
def score_of(code: U32) -> L.WDL:
  match code:
    case 1: L.Win{}
    case 2: L.Loss{}
    case _: L.Draw{}

def score(code: U32) -> L.WDL: score_of(U32.and(code, 3))

def packed(n: Nat, code: U32) -> Table:
  match n:
    case 0n: Uniform{score(code)}
    case 1n+j: Packed{j, code}

def shift(j: Nat) -> Nat: U32.to_nat(U32.shln(2, j))

def section(high: Bool, j: Nat, +code: U32) -> U32:
  match high:
    case False{}: code
    case True{}: U32.shrn(code, shift(j))

def packed_read(n: Nat, +code: U32, +k: Addr.Key) -> L.WDL:
  match n:
    case 0n: score(code)
    case 1n++j: packed_read(j, section(Addr.odd(k), j, code), Addr.half(k))

def child(high: Bool, t: Table) -> Table:
  match high t:
    case _ Uniform{v}: Uniform{v}
    case +h Packed{+j, c}: packed(j, section(h, j, c))
    case False{} Fork{l, _}: l
    case True{} Fork{_, r}: r

def choose(high: Bool, a: Unit -> L.WDL, b: Unit -> L.WDL) -> L.WDL:
  match high:
    case False{}: a(Unit{})
    case True{}: b(Unit{})

# Traverse the address least-significant bit first.
def read(t: Table, +k: Addr.Key) -> L.WDL:
  match t:
    case Uniform{v}: v
    case Packed{j, c}: packed_read(1n+j, c, k)
    case Fork{l, r}: choose(Addr.odd(k), u => read(l, Addr.half(k)), u => read(r, Addr.half(k)))

# Four-man indices fit in one machine word. Walk them without allocating
# a three-word address at each branch.
def read_small(t: Table, +k: U32) -> L.WDL:
  match t:
    case Uniform{v}: v
    case Packed{j, c}: packed_read(1n+j, c, Addr.small(k))
    case Fork{l, r}: choose(Addr.odd(Addr.small(k)), u => read_small(l, U32.shr(k)), u => read_small(r, U32.shr(k)))

def select_exact(+high: Bool, l: Unit -> L.WDL, r: Unit -> L.WDL, a: Unit -> L.WDL, b: Unit -> L.WDL,
    lhs: {l(Unit{}) == a(Unit{}) : L.WDL}, rhs: {r(Unit{}) == b(Unit{}) : L.WDL}) ->
    {choose(high, l, r) == choose(high, a, b) : L.WDL}:
  match high:
    case False{}: lhs
    case True{}: rhs

def small_exact(+t: Table, +k: U32) -> {read_small(t, k) == read(t, Addr.small(k)) : L.WDL}:
  match t:
    case Uniform{_}: {==}
    case Packed{_, _}: {==}
    case Fork{+l, +r}:
      +next = U32.shr(k)
      select_exact(Addr.odd(Addr.small(k)), u => read_small(l, next), u => read_small(r, next),
        u => read(l, Addr.small(next)), u => read(r, Addr.small(next)), small_exact(l, next), small_exact(r, next))

def merged(+v: L.WDL, +w: L.WDL, +eq: Maybe<&2, {v == w : L.WDL}>) ->
    {child(False{}, merge(v, w, eq)) == Uniform{v} : Table} & {child(True{}, merge(v, w, eq)) == Uniform{w} : Table}:
  match eq:
    case None{}: ({==}, {==})
    case Some{e}: ({==}, Equal.cong(L.WDL, Table, x => Uniform{x}, v, w, e))

def joined(+a: Table, +b: Table) -> {child(False{}, join(a, b)) == a : Table} & {child(True{}, join(a, b)) == b : Table}:
  match a b:
    case Uniform{+v} Uniform{+w}: merged(v, w, equal(v, w))
    case Uniform{v} Fork{l, r}: ({==}, {==})
    case Fork{l, r} _: ({==}, {==})
    case Uniform{_} Packed{_, _}: ({==}, {==})
    case Packed{_, _} _: ({==}, {==})

def next_prefix(high: Bool, bit: Addr.Key, prefix: Addr.Key) -> Addr.Key:
  match high:
    case False{}: prefix
    case True{}: Addr.combine(prefix, bit)

def address(n: Nat, +bit: Addr.Key, +prefix: Addr.Key, +k: Addr.Key) -> Addr.Key:
  match n:
    case 0n: prefix
    case 1n++d: address(d, Addr.double(bit), next_prefix(Addr.odd(k), bit, prefix), Addr.half(k))

def Good(-score: @+key: Addr.Key -> L.WDL, n: Nat, +bit: Addr.Key, +prefix: Addr.Key, +t: Table) -> Data:
  match n:
    case 0n: {t == Uniform{score(prefix)} : Table}
    case 1n++d: Sigma<&2, &2, Good(score, d, Addr.double(bit), prefix, child(False{}, t)),
                  _ => Good(score, d, Addr.double(bit), Addr.combine(prefix, bit), child(True{}, t))>

def children_with(-score: @+key: Addr.Key -> L.WDL, +d: Nat, +bit: Addr.Key, +prefix: Addr.Key, +l: Table, +r: Table,
    pair: {child(False{}, join(l, r)) == l : Table} & {child(True{}, join(l, r)) == r : Table},
    lhs: Good(score, d, Addr.double(bit), prefix, l), rhs: Good(score, d, Addr.double(bit), Addr.combine(prefix, bit), r)) ->
    Good(score, 1n+d, bit, prefix, join(l, r)):
  (a, b) = pair
  %Equal.sym(Table, child(False{}, join(l, r)), l, a) :
    Sigma<&2, &2, Good(score, d, Addr.double(bit), prefix, _), u => Good(score, d, Addr.double(bit), Addr.combine(prefix, bit), child(True{}, join(l, r)))>
  %Equal.sym(Table, child(True{}, join(l, r)), r, b) :
    Sigma<&2, &2, Good(score, d, Addr.double(bit), prefix, l), u => Good(score, d, Addr.double(bit), Addr.combine(prefix, bit), _)>
  (lhs, rhs)

def children(-score: @+key: Addr.Key -> L.WDL, +d: Nat, +bit: Addr.Key, +prefix: Addr.Key, +l: Table, +r: Table,
    lhs: Good(score, d, Addr.double(bit), prefix, l), rhs: Good(score, d, Addr.double(bit), Addr.combine(prefix, bit), r)) ->
    Good(score, 1n+d, bit, prefix, join(l, r)):
  children_with(score, d, bit, prefix, l, r, joined(l, r), lhs, rhs)

def packed_exact(+n: Nat, +code: U32, +k: Addr.Key) -> {packed_read(n, code, k) == read(packed(n, code), k) : L.WDL}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def branch_read(+k: Addr.Key, +t: Table, +high: Bool, is_high: {Addr.odd(k) == high : Bool}) ->
    {read(t, k) == read(child(high, t), Addr.half(k)) : L.WDL}:
  match t high:
    case Packed{+j, +c} False{}:
      %Equal.sym(Bool, Addr.odd(k), False{}, is_high) : {packed_read(j, section(_, j, c), Addr.half(k)) == read(packed(j, section(False{}, j, c)), Addr.half(k)) : L.WDL}
      packed_exact(j, section(False{}, j, c), Addr.half(k))
    case Packed{+j, +c} True{}:
      %Equal.sym(Bool, Addr.odd(k), True{}, is_high) : {packed_read(j, section(_, j, c), Addr.half(k)) == read(packed(j, section(True{}, j, c)), Addr.half(k)) : L.WDL}
      packed_exact(j, section(True{}, j, c), Addr.half(k))
    case Uniform{v} True{}: {==}
    case Uniform{v} False{}: {==}
    case Fork{+l, +r} False{}:
      %Equal.sym(Bool, Addr.odd(k), False{}, is_high) :
        {choose(_, u => read(l, Addr.half(k)), u => read(r, Addr.half(k))) == read(l, Addr.half(k)) : L.WDL}
      {==}
    case Fork{+l, +r} True{}:
      %Equal.sym(Bool, Addr.odd(k), True{}, is_high) :
        {choose(_, u => read(l, Addr.half(k)), u => read(r, Addr.half(k))) == read(r, Addr.half(k)) : L.WDL}
      {==}

def select_good(-score: @+key: Addr.Key -> L.WDL, +d: Nat, +bit: Addr.Key, +prefix: Addr.Key, +t: Table, +high: Bool,
                good: Good(score, 1n+d, bit, prefix, t)) -> Good(score, d, Addr.double(bit), next_prefix(high, bit, prefix), child(high, t)):
  match high:
    case False{}:
      (l, _) = good
      l
    case True{}:
      (_, r) = good
      r

def correct(-score: @+key: Addr.Key -> L.WDL, +n: Nat, +bit: Addr.Key, +prefix: Addr.Key, +t: Table, +k: Addr.Key, good: Good(score, n, bit, prefix, t)) ->
    {read(t, k) == score(address(n, bit, prefix, k)) : L.WDL}:
  match n:
    case 0n: Equal.cong(Table, L.WDL, tree => read(tree, k), t, Uniform{score(prefix)}, good)
    case 1n++d:
      +hi = Addr.odd(k)
      Equal.trans(L.WDL, read(t, k), read(child(hi, t), Addr.half(k)), score(address(1n+d, bit, prefix, k)),
        branch_read(k, t, hi, {==}), correct(score, d, Addr.double(bit), next_prefix(hi, bit, prefix), child(hi, t), Addr.half(k),
          select_good(score, d, bit, prefix, t, hi, good)))
