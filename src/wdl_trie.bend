import Base
import ../laws/laws.bend as L
import ./three_man_index.bend as I

# A constant subtree represents every address below it with a single WDL.
type Table is Data:
  Uniform{v: L.WDL}
  Fork{lo: Table, hi: Table}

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

def child(high: Bool, t: Table) -> Table:
  match high t:
    case _ Uniform{v}: Uniform{v}
    case False{} Fork{l, _}: l
    case True{} Fork{_, r}: r

def choose(high: Bool, a: Unit -> L.WDL, b: Unit -> L.WDL) -> L.WDL:
  match high:
    case False{}: a(Unit{})
    case True{}: b(Unit{})

def read(t: Table, +k: U32) -> L.WDL:
  match t:
    case Uniform{v}: v
    case Fork{l, r}: choose(I.bit(k, 1), u => read(l, U32.shr(k)), u => read(r, U32.shr(k)))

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

def next_prefix(high: Bool, bit: U32, prefix: U32) -> U32:
  match high:
    case False{}: prefix
    case True{}: U32.or(prefix, bit)

def address(n: Nat, +bit: U32, +prefix: U32, +k: U32) -> U32:
  match n:
    case 0n: prefix
    case 1n++d: address(d, U32.shl(bit), next_prefix(I.bit(k, 1), bit, prefix), U32.shr(k))

def Good(-score: @+key:U32 -> L.WDL, n: Nat, +bit: U32, +prefix: U32, +t: Table) -> Data:
  match n:
    case 0n: {t == Uniform{score(prefix)} : Table}
    case 1n++d: Sigma<&2, &2, Good(score, d, U32.shl(bit), prefix, child(False{}, t)),
                  _ => Good(score, d, U32.shl(bit), U32.or(prefix, bit), child(True{}, t))>

def children_with(-score: @+key:U32 -> L.WDL, +d: Nat, +bit: U32, +prefix: U32, +l: Table, +r: Table,
    pair: {child(False{}, join(l, r)) == l : Table} & {child(True{}, join(l, r)) == r : Table},
    lhs: Good(score, d, U32.shl(bit), prefix, l), rhs: Good(score, d, U32.shl(bit), U32.or(prefix, bit), r)) ->
    Good(score, 1n+d, bit, prefix, join(l, r)):
  (a, b) = pair
  %Equal.sym(Table, child(False{}, join(l, r)), l, a) :
    Sigma<&2, &2, Good(score, d, U32.shl(bit), prefix, _), u => Good(score, d, U32.shl(bit), U32.or(prefix, bit), child(True{}, join(l, r)))>
  %Equal.sym(Table, child(True{}, join(l, r)), r, b) :
    Sigma<&2, &2, Good(score, d, U32.shl(bit), prefix, l), u => Good(score, d, U32.shl(bit), U32.or(prefix, bit), _)>
  (lhs, rhs)

def children(-score: @+key:U32 -> L.WDL, +d: Nat, +bit: U32, +prefix: U32, +l: Table, +r: Table,
    lhs: Good(score, d, U32.shl(bit), prefix, l), rhs: Good(score, d, U32.shl(bit), U32.or(prefix, bit), r)) ->
    Good(score, 1n+d, bit, prefix, join(l, r)):
  children_with(score, d, bit, prefix, l, r, joined(l, r), lhs, rhs)

def branch_read(+k: U32, +t: Table, +high: Bool, is_high: {I.bit(k, 1) == high : Bool}) ->
    {read(t, k) == read(child(high, t), U32.shr(k)) : L.WDL}:
  match t high:
    case Uniform{v} True{}: {==}
    case Uniform{v} False{}: {==}
    case Fork{+l, +r} False{}:
      %Equal.sym(Bool, I.bit(k, 1), False{}, is_high) :
        {choose(_, u => read(l, U32.shr(k)), u => read(r, U32.shr(k))) == read(l, U32.shr(k)) : L.WDL}
      {==}
    case Fork{+l, +r} True{}:
      %Equal.sym(Bool, I.bit(k, 1), True{}, is_high) :
        {choose(_, u => read(l, U32.shr(k)), u => read(r, U32.shr(k))) == read(r, U32.shr(k)) : L.WDL}
      {==}

def select_good(-score: @+key:U32 -> L.WDL, +d: Nat, +bit: U32, +prefix: U32, +t: Table, +high: Bool,
                good: Good(score, 1n+d, bit, prefix, t)) -> Good(score, d, U32.shl(bit), next_prefix(high, bit, prefix), child(high, t)):
  match high:
    case False{}:
      (l, _) = good
      l
    case True{}:
      (_, r) = good
      r

def correct(-score: @+key:U32 -> L.WDL, +n: Nat, +bit: U32, +prefix: U32, +t: Table, +k: U32, good: Good(score, n, bit, prefix, t)) ->
    {read(t, k) == score(address(n, bit, prefix, k)) : L.WDL}:
  match n:
    case 0n: Equal.cong(Table, L.WDL, tree => read(tree, k), t, Uniform{score(prefix)}, good)
    case 1n++d:
      +hi = I.bit(k, 1)
      Equal.trans(L.WDL, read(t, k), read(child(hi, t), U32.shr(k)), score(address(1n+d, bit, prefix, k)),
        branch_read(k, t, hi, {==}), correct(score, d, U32.shl(bit), next_prefix(hi, bit, prefix), child(hi, t), U32.shr(k),
          select_good(score, d, bit, prefix, t, hi, good)))
