import Base
import ./wave_map.bend as Map
import ./wave_page.bend as Page
import ./table_address.bend as Addr
import ../laws/laws.bend as L

# A constant subtree represents every address below it with a single WDL.
type Table is Data:
  Uniform{v: L.WDL}
  Slab{depth: Nat, bit: Addr.Key, prefix: Addr.Key, scheme: Map.Scheme, page: Page.Page}
  Fork{lo: Table, hi: Table}
  Packed{levels_below: Nat, codes: U32}
  Quad{ll: Table, lr: Table, rl: Table, rr: Table}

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

# Final tables group two levels wherever both children are forks.
# This removes one dependent memory read for every two address bits.
def group(a: Table, b: Table) -> Table:
  match a b:
    case Fork{l, r} Fork{x, y}: Quad{l, r, x, y}
    case _ _: join(a, b)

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

def next_prefix(high: Bool, bit: Addr.Key, prefix: Addr.Key) -> Addr.Key:
  match high:
    case False{}: prefix
    case True{}: Addr.combine(prefix, bit)

def address(n: Nat, +bit: Addr.Key, +prefix: Addr.Key, +k: Addr.Key) -> Addr.Key:
  match n:
    case 0n: prefix
    case 1n++d: address(d, Addr.double(bit), next_prefix(Addr.odd(k), bit, prefix), Addr.half(k))

def plane(n: Nat, bit: Addr.Key, prefix: Addr.Key, s: Map.Scheme, t: Page.Page) -> Table:
  match n:
    case 0n: Uniform{Map.score(s,t,Addr.low(prefix))}
    case 1n+j: Slab{j,bit,prefix,s,t}

def child(high: Bool, t: Table) -> Table:
  match high t:
    case _ Uniform{v}: Uniform{v}
    case h Slab{j,+b,p,s,m}: plane(j,Addr.double(b),next_prefix(h,b,p),s,m)
    case +h Packed{+j, c}: packed(j, section(h, j, c))
    case False{} Fork{l, _}: l
    case True{} Fork{_, r}: r
    case False{} Quad{a, b, _, _}: Fork{a, b}
    case True{} Quad{_, _, c, d}: Fork{c, d}

# Carry two decisions into the match. An ordinary fork still consumes
# one bit. A quad can go straight to a grandchild.
def dive(t: Table, +k: Addr.Key, high: Bool, +far: Bool) -> L.WDL:
  match t high far:
    case Uniform{v} _ _: v
    case Slab{j,b,p,s,m} _ _: Map.score(s,m,Addr.low(address(1n+j,b,p,k)))
    case Packed{j, c} _ _: packed_read(1n+j, c, k)
    case Fork{l, _} False{} _: dive(l, Addr.half(k), far, Addr.odd(Addr.half(Addr.half(k))))
    case Fork{_, r} True{} _: dive(r, Addr.half(k), far, Addr.odd(Addr.half(Addr.half(k))))
    case Quad{t, _, _, _} False{} False{}:
      +next = Addr.half(Addr.half(k))
      dive(t, next, Addr.odd(next), Addr.odd(Addr.half(next)))
    case Quad{_, t, _, _} False{} True{}:
      +next = Addr.half(Addr.half(k))
      dive(t, next, Addr.odd(next), Addr.odd(Addr.half(next)))
    case Quad{_, _, t, _} True{} False{}:
      +next = Addr.half(Addr.half(k))
      dive(t, next, Addr.odd(next), Addr.odd(Addr.half(next)))
    case Quad{_, _, _, t} True{} True{}:
      +next = Addr.half(Addr.half(k))
      dive(t, next, Addr.odd(next), Addr.odd(Addr.half(next)))

def seek(t: Table, +k: Addr.Key, high: Bool) -> L.WDL: dive(t, k, high, Addr.odd(Addr.half(k)))

def read(t: Table, +k: Addr.Key) -> L.WDL: seek(t, k, Addr.odd(k))

def read_small(t: Table, k: U32) -> L.WDL: read(t, Addr.small(k))

def small_exact(+t: Table, +k: U32) -> {read_small(t, k) == read(t, Addr.small(k)) : L.WDL}: {==}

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
    case Uniform{_} Quad{_, _, _, _}: ({==}, {==})
    case Quad{_, _, _, _} _: ({==}, {==})
    case Uniform{_} Slab{_,_,_,_,_}: ({==},{==})
    case Slab{_,_,_,_,_} _: ({==},{==})

def grouped(+a: Table, +b: Table) -> {child(False{}, group(a, b)) == a : Table} & {child(True{}, group(a, b)) == b : Table}:
  match a b:
    case Fork{_, _} Fork{_, _}: ({==}, {==})
    case Fork{_, _} Uniform{_}: joined(a, b)
    case Fork{_, _} Packed{_, _}: joined(a, b)
    case Fork{_, _} Quad{_, _, _, _}: joined(a, b)
    case Uniform{_} _: joined(a, b)
    case Packed{_, _} _: joined(a, b)
    case Quad{_, _, _, _} _: joined(a, b)
    case Fork{_,_} Slab{_,_,_,_,_}: joined(a,b)
    case Slab{_,_,_,_,_} _: joined(a,b)

def Good(-score: @+key: Addr.Key -> L.WDL, n: Nat, +bit: Addr.Key, +prefix: Addr.Key, +t: Table) -> Data:
  match n:
    case 0n: {t == Uniform{score(prefix)} : Table}
    case 1n++d: Sigma<&2, &2, Good(score, d, Addr.double(bit), prefix, child(False{}, t)),
                  _ => Good(score, d, Addr.double(bit), Addr.combine(prefix, bit), child(True{}, t))>

def children_with(-score: @+key: Addr.Key -> L.WDL, +d: Nat, +bit: Addr.Key, +prefix: Addr.Key, +l: Table, +r: Table, +parent: Table,
    pair: {child(False{}, parent) == l : Table} & {child(True{}, parent) == r : Table},
    lhs: Good(score, d, Addr.double(bit), prefix, l), rhs: Good(score, d, Addr.double(bit), Addr.combine(prefix, bit), r)) ->
    Good(score, 1n+d, bit, prefix, parent):
  (a, b) = pair
  %Equal.sym(Table, child(False{}, parent), l, a) :
    Sigma<&2, &2, Good(score, d, Addr.double(bit), prefix, _), u => Good(score, d, Addr.double(bit), Addr.combine(prefix, bit), child(True{}, parent))>
  %Equal.sym(Table, child(True{}, parent), r, b) :
    Sigma<&2, &2, Good(score, d, Addr.double(bit), prefix, l), u => Good(score, d, Addr.double(bit), Addr.combine(prefix, bit), _)>
  (lhs, rhs)

def children(-score: @+key: Addr.Key -> L.WDL, +d: Nat, +bit: Addr.Key, +prefix: Addr.Key, +l: Table, +r: Table,
    lhs: Good(score, d, Addr.double(bit), prefix, l), rhs: Good(score, d, Addr.double(bit), Addr.combine(prefix, bit), r)) ->
    Good(score, 1n+d, bit, prefix, join(l, r)):
  children_with(score, d, bit, prefix, l, r, join(l, r), joined(l, r), lhs, rhs)

def groups(-score: @+key: Addr.Key -> L.WDL, +d: Nat, +bit: Addr.Key, +prefix: Addr.Key, +l: Table, +r: Table,
    lhs: Good(score, d, Addr.double(bit), prefix, l), rhs: Good(score, d, Addr.double(bit), Addr.combine(prefix, bit), r)) ->
    Good(score, 1n+d, bit, prefix, group(l, r)):
  children_with(score, d, bit, prefix, l, r, group(l, r), grouped(l, r), lhs, rhs)

def packed_exact(+n: Nat, +code: U32, +k: Addr.Key) -> {packed_read(n, code, k) == read(packed(n, code), k) : L.WDL}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def quad_step(+k: Addr.Key, +a: Table, +b: Table, +c: Table, +d: Table, +high: Bool, +far: Bool) ->
    {dive(Quad{a, b, c, d}, k, high, far) == seek(child(high, Quad{a, b, c, d}), Addr.half(k), far) : L.WDL}:
  match high far:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def plane_read(+n: Nat, +bit: Addr.Key, +prefix: Addr.Key, +s: Map.Scheme, +t: Page.Page, +k: Addr.Key) ->
    {Map.score(s,t,Addr.low(address(n,bit,prefix,k))) == read(plane(n,bit,prefix,s,t),k) : L.WDL}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def branch_read(+k: Addr.Key, +t: Table, +high: Bool, is_high: {Addr.odd(k) == high : Bool}) ->
    {read(t, k) == read(child(high, t), Addr.half(k)) : L.WDL}:
  match t high:
    case Slab{+d,+b,+p,+s,+m} True{}:
      %Equal.sym(Bool,Addr.odd(k),True{},is_high) :
        {Map.score(s,m,Addr.low(address(d,Addr.double(b),next_prefix(_,b,p),Addr.half(k)))) == read(child(True{},t),Addr.half(k)) : L.WDL}
      plane_read(d,Addr.double(b),next_prefix(True{},b,p),s,m,Addr.half(k))
    case Slab{+d,+b,+p,+s,+m} False{}:
      %Equal.sym(Bool,Addr.odd(k),False{},is_high) :
        {Map.score(s,m,Addr.low(address(d,Addr.double(b),next_prefix(_,b,p),Addr.half(k)))) == read(child(False{},t),Addr.half(k)) : L.WDL}
      plane_read(d,Addr.double(b),next_prefix(False{},b,p),s,m,Addr.half(k))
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
        {seek(Fork{l, r}, k, _) == read(l, Addr.half(k)) : L.WDL}
      {==}
    case Fork{+l, +r} True{}:
      %Equal.sym(Bool, Addr.odd(k), True{}, is_high) :
        {seek(Fork{l, r}, k, _) == read(r, Addr.half(k)) : L.WDL}
      {==}
    case Quad{+a, +b, +c, +d} +h:
      %Equal.sym(Bool, Addr.odd(k), h, is_high) :
        {seek(t, k, _) == read(child(h, t), Addr.half(k)) : L.WDL}
      quad_step(k, a, b, c, d, h, Addr.odd(Addr.half(k)))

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
