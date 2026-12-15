import Base
import ./profile_table.bend as Profiles
import ./array_image.bend as A
import ./array_profiles.bend as V
import ./table_address.bend as Key
import ./wdl_trie.bend as T
import ./four_man_material.bend as M
import ./four_man_graph.bend as D
import ./four_man_queue.bend as Queue
import ./four_man_layers.bend as G
import ./four_man_index.bend as I
import ./rank_array.bend as Ranks
import ./retrograde.bend as R
import ./graph_profiles.bend as Q
import ./clock_profile.bend as P

# The goal of this proof is to avoid a random trie lookup on each
# reflected position. If two slots select the same representative in the
# linear array, expansion necessarily gives them the same clock profile.
def location(s: D.Layout, k: Key.Key, sort: Bool) -> U32:
  Queue.index(Queue.representative(D.frame(s, k), sort))

def select(on: Bool, m: A.Snapshot, j: U32) -> P.Profile:
  match on:
    case False{}: P.Drawn{}
    case True{}: R.profile(A.read(m, j))

def value(+s: D.Layout, +k: Key.Key, sort: Bool, m: A.Snapshot) -> P.Profile:
  select(D.candidates(s, k), m, location(s, k, sort))

def tree(n: Nat, +bit: Key.Key, +k: Key.Key, +s: D.Layout, +sort: Bool, +m: A.Snapshot) -> Q.Ranks:
  match n:
    case 0n: Q.Rank{value(s, k, sort, m)}
    case 1n++d:
      +next = Key.double(bit)
      Q.join(tree(d, next, k, s, sort, m), tree(d, next, Key.combine(k, bit), s, sort, m))

def leaf(+on: Bool, +j: U32, +m: A.Snapshot) ->
    {Queue.leaf(on, j, A.restore(m)) == (A.restore(m), Q.Rank{select(on, m, j)}) : Array<U32> & Q.Ranks}:
  match on:
    case False{}: {==}
    case True{}:
      Equal.cong(Array<U32> & U32, Array<U32> & Q.Ranks, x => Ranks.rank(x), Array.get(U32, A.restore(m), j),
        (A.restore(m), A.read(m, j)), A.exact(m, j))

def walked(+n: Nat, +bit: Key.Key, +k: Key.Key, +s: D.Layout, +sort: Bool, +m: A.Snapshot, +prev: Maybe<&2, Q.Ranks>) ->
    {Queue.walk(n, Key.low(bit), Key.low(k), s, sort, (A.restore(m), prev)) ==
      Ranks.joined(prev, (A.restore(m), tree(n, bit, k, s, sort, m))) : Array<U32> & Q.Ranks}:
  match n bit k:
    case 0n _ _:
      match s:
        case D.Layout{_, _, _}:
          +on = D.candidates(s, k)
          +j = location(s, k, sort)
          Equal.cong(Array<U32> & Q.Ranks, Array<U32> & Q.Ranks, x => Ranks.joined(prev, x),
            Queue.leaf(on, j, A.restore(m)), (A.restore(m), Q.Rank{select(on, m, j)}), leaf(on, j, m))
    case 1n++d Key.Words{+b, _, _} Key.Words{+v, _, _}:
      +next = Key.double(bit)
      +j = Key.combine(k, bit)
      +l = tree(d, next, k, s, sort, m)
      +r = tree(d, next, j, s, sort, m)
      rhs = Ranks.joined(prev, (A.restore(m), Q.join(l, r)))
      %Equal.sym(Array<U32> & Q.Ranks, Queue.freeze(d, U32.shl(b), v, s, sort, A.restore(m)), (A.restore(m), l),
        walked(d, next, k, s, sort, m, None{})) :
        {Ranks.joined(prev, Queue.walk(d, U32.shl(b), U32.or(v, b), s, sort, Ranks.left(_))) == rhs : Array<U32> & Q.Ranks}
      Equal.cong(Array<U32> & Q.Ranks, Array<U32> & Q.Ranks, x => Ranks.joined(prev, x),
        Queue.walk(d, U32.shl(b), U32.or(v, b), s, sort, (A.restore(m), Some{l})), (A.restore(m), Q.join(l, r)),
        walked(d, next, j, s, sort, m, Some{l}))

def single(+n: Nat, +bit: Key.Key, +k: Key.Key, +s: D.Layout, +sort: Bool, +m: A.Snapshot) ->
    {Ranks.finish(Queue.freeze(n, Key.low(bit), Key.low(k), s, sort, A.restore(m))) == tree(n, bit, k, s, sort, m) : Q.Ranks}:
  Equal.cong(Array<U32> & Q.Ranks, Q.Ranks, x => Ranks.finish(x), Queue.freeze(n, Key.low(bit), Key.low(k), s, sort, A.restore(m)),
    (A.restore(m), tree(n, bit, k, s, sort, m)), walked(n, bit, k, s, sort, m, None{}))

def pair(+a: Q.Ranks, +b: Q.Ranks, +l: Q.Ranks, +r: Q.Ranks, left: {a == l : Q.Ranks}, right: {b == r : Q.Ranks}) ->
    {Q.join(a, b) == Q.join(l, r) : Q.Ranks}:
  %left : {Q.join(a, b) == Q.join(_, r) : Q.Ranks}
  %right : {Q.join(a, b) == Q.join(a, _) : Q.Ranks}
  {==}

def blocks(+i: Nat, +n: Nat, +bit: Key.Key, +k: Key.Key, +s: D.Layout, +sort: Bool, +m: A.Snapshot) ->
    {Queue.blocks(i, n, Key.low(bit), Key.low(k), s, sort, Array.clone(U32, A.restore(m))) ==
      tree(n, bit, k, s, sort, m) : Q.Ranks}:
  match i n bit k:
    case _ 0n _ _:
      %Equal.sym(Array<U32> & Array<U32>, Array.clone(U32, A.restore(m)), (A.restore(m), A.restore(m)), A.copies(m)) :
        {Queue.blocks(i, 0n, Key.low(bit), Key.low(k), s, sort, _) == tree(0n, bit, k, s, sort, m) : Q.Ranks}
      single(0n, bit, k, s, sort, m)
    case 0n 1n++d Key.Words{+b, _, _} Key.Words{+v, _, _}:
      +next = Key.double(bit)
      +j = Key.combine(k, bit)
      %Equal.sym(Array<U32> & Array<U32>, Array.clone(U32, A.restore(m)), (A.restore(m), A.restore(m)), A.copies(m)) :
        {Queue.blocks(0n, n, b, v, s, sort, _) == tree(n, bit, k, s, sort, m) : Q.Ranks}
      pair(Ranks.finish(Queue.freeze(d, U32.shl(b), v, s, sort, A.restore(m))), Ranks.finish(Queue.freeze(d, U32.shl(b), U32.or(v, b), s, sort, A.restore(m))),
        tree(d, next, k, s, sort, m), tree(d, next, j, s, sort, m), single(d, next, k, s, sort, m), single(d, next, j, s, sort, m))
    case 1n++h 1n++d Key.Words{+b, _, _} Key.Words{+v, _, _}:
      +next = Key.double(bit)
      +j = Key.combine(k, bit)
      %Equal.sym(Array<U32> & Array<U32>, Array.clone(U32, A.restore(m)), (A.restore(m), A.restore(m)), A.copies(m)) :
        {Queue.blocks(i, n, b, v, s, sort, _) == tree(n, bit, k, s, sort, m) : Q.Ranks}
      pair(Queue.blocks(h, d, U32.shl(b), v, s, sort, Array.clone(U32, A.restore(m))), Queue.blocks(h, d, U32.shl(b), U32.or(v, b), s, sort, Array.clone(U32, A.restore(m))),
        tree(d, next, k, s, sort, m), tree(d, next, j, s, sort, m), blocks(h, d, next, k, s, sort, m), blocks(h, d, next, j, s, sort, m))

def sort(s: D.Layout) -> Bool:
  match s:
    case D.Layout{p, _, _}: I.ordered_pair(p)

def width(s: D.Layout) -> Nat:
  match s:
    case D.Layout{_, _, w}: w

def frozen(q: Nat, n: Nat, bit: Key.Key, k: Key.Key, +s: D.Layout, m: A.Snapshot) -> Q.Ranks:
  Q.prefix(q, tree(n, bit, k, s, sort(s), m))

def all(+s: D.Layout, m: A.Snapshot) -> Q.Ranks:
  frozen(18n, width(s), Key.one(), Key.zero(), s, m)

def Valid(+s: D.Layout, +t: Q.Ranks) -> Data:
  Sigma<&2, &2, A.Snapshot, m => {t == all(s, m) : Q.Ranks}>

def expanded(+s: D.Layout, -a: Array<U32>, saved: A.Saved(a)) ->
    Valid(s, Queue.expand(width(s), s, sort(s), a)):
  (+m, eq) = saved
  %Equal.sym(Array<U32>, a, A.restore(m), eq) : Valid(s, Queue.expand(width(s), s, sort(s), _))
  (m, Equal.cong(Q.Ranks, Q.Ranks, t => Q.prefix(18n, t),
    Queue.blocks(2n, width(s), 1, 0, s, sort(s), Array.clone(U32, A.restore(m))), tree(width(s), Key.one(), Key.zero(), s, sort(s), m),
    blocks(2n, width(s), Key.one(), Key.zero(), s, sort(s), m)))

def proposed(+w: Nat, +p: M.Pairing, +owner: Bool, +g: G.Graph) ->
    Valid(D.Layout{p, owner, w}, Queue.proposal(w, p, owner, g)):
  expanded(D.Layout{p, owner, w}, Queue.labels(w, p, g), A.image(Queue.labels(w, p, g)))

# Grouping two levels and merging equal siblings preserve both children.
def grouped(+h: Bool, +l: Q.Ranks, +r: Q.Ranks) ->
    {Q.child(h, Q.grouped(l, r)) == Q.child(h, Q.Branch{l, r}) : Q.Ranks}:
  match h l r:
    case _ Q.Rank{_} _: {==}
    case _ Q.Quad{_, _, _, _} _: {==}
    case _ Q.Branch{_, _} Q.Rank{_}: {==}
    case _ Q.Branch{_, _} Q.Quad{_, _, _, _}: {==}
    case False{} Q.Branch{_, _} Q.Branch{_, _}: {==}
    case True{} Q.Branch{_, _} Q.Branch{_, _}: {==}

def before(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+d: d

def compressed(+h: Bool, +q: Nat, +l: Q.Ranks, +r: Q.Ranks) ->
    {Q.child(h, Q.prefix(1n+q, Q.Branch{l, r})) == Q.prefix(q, Q.child(h, Q.Branch{l, r})) : Q.Ranks}:
  match h:
    case False{}: grouped(h, Q.prefix(q, l), Q.prefix(q, r))
    case True{}: grouped(h, Q.prefix(q, l), Q.prefix(q, r))

def constant(+q: Nat, +p: P.Profile) -> {Q.prefix(q, Q.Rank{p}) == Q.Rank{p} : Q.Ranks}:
  match q:
    case 0n: {==}
    case 1n+_: {==}

def packed(+h: Bool, +q: Nat, +eq: Bool, +a: P.Profile, +b: P.Profile) ->
    {Q.child(h, Q.prefix(1n+q, Q.merge(eq, a, b))) == Q.prefix(q, Q.child(h, Q.merge(eq, a, b))) : Q.Ranks}:
  match h eq:
    case False{} True{}: Equal.sym(Q.Ranks, Q.prefix(q, Q.Rank{a}), Q.Rank{a}, constant(q, a))
    case True{} True{}: Equal.sym(Q.Ranks, Q.prefix(q, Q.Rank{a}), Q.Rank{a}, constant(q, a))
    case _ False{}: compressed(h, q, Q.Rank{a}, Q.Rank{b})

def child(+h: Bool, +q: Nat, +l: Q.Ranks, +r: Q.Ranks) ->
    {Q.child(h, Q.prefix(q, Q.join(l, r))) == Q.prefix(before(q), Q.child(h, Q.join(l, r))) : Q.Ranks}:
  match q l r:
    case 0n _ _: {==}
    case 1n++d Q.Rank{+a} Q.Rank{+b}: packed(h, d, Profiles.equal(a, b), a, b)
    case 1n++d Q.Rank{_} Q.Branch{_, _}: compressed(h, d, l, r)
    case 1n++d Q.Rank{_} Q.Quad{_, _, _, _}: compressed(h, d, l, r)
    case 1n++d Q.Branch{_, _} _: compressed(h, d, l, r)
    case 1n++d Q.Quad{_, _, _, _} _: compressed(h, d, l, r)

def side(+h: Bool, +q: Nat, +d: Nat, +next: Key.Key, +bit: Key.Key, +k: Key.Key, +s: D.Layout, +m: A.Snapshot) ->
    {Q.prefix(q, Q.child(h, Q.Branch{tree(d, next, k, s, sort(s), m), tree(d, next, Key.combine(k, bit), s, sort(s), m)})) ==
      frozen(q, d, next, T.next_prefix(h, bit, k), s, m) : Q.Ranks}:
  match h:
    case False{}: {==}
    case True{}: {==}

def subtree(+h: Bool, +q: Nat, +d: Nat, +bit: Key.Key, +k: Key.Key, +s: D.Layout, +m: A.Snapshot) ->
    {Q.child(h, frozen(q, 1n+d, bit, k, s, m)) == frozen(before(q), d, Key.double(bit), T.next_prefix(h, bit, k), s, m) : Q.Ranks}:
  +next = Key.double(bit)
  +l = tree(d, next, k, s, sort(s), m)
  +r = tree(d, next, Key.combine(k, bit), s, sort(s), m)
  %Equal.sym(Q.Ranks, Q.child(h, Q.prefix(q, Q.join(l, r))), Q.prefix(before(q), Q.child(h, Q.join(l, r))), child(h, q, l, r)) :
    {_ == frozen(before(q), d, next, T.next_prefix(h, bit, k), s, m) : Q.Ranks}
  %Equal.sym(Q.Ranks, Q.child(h, Q.join(l, r)), Q.child(h, Q.Branch{l, r}), V.joined(h, l, r)) :
    {Q.prefix(before(q), _) == frozen(before(q), d, next, T.next_prefix(h, bit, k), s, m) : Q.Ranks}
  side(h, before(q), d, next, bit, k, s, m)

def lookup(+n: Nat, +q: Nat, +bit: Key.Key, +k: Key.Key, +s: D.Layout, +m: A.Snapshot, +j: U32) ->
    {Q.lookup(frozen(q, n, bit, k, s, m), j) == value(s, T.address(n, bit, k, Key.small(j)), sort(s), m) : P.Profile}:
  match n:
    case 0n:
      %Equal.sym(Q.Ranks, frozen(q, 0n, bit, k, s, m), Q.Rank{value(s, k, sort(s), m)}, constant(q, value(s, k, sort(s), m))) :
        {Q.lookup(_, j) == value(s, k, sort(s), m) : P.Profile}
      {==}
    case 1n++d:
      +t = frozen(q, n, bit, k, s, m)
      +v = value(s, T.address(n, bit, k, Key.small(j)), sort(s), m)
      +h = Q.bit(j)
      +p = Q.child(h, t)
      +a = Key.double(bit)
      +b = T.next_prefix(h, bit, k)
      %Equal.sym(P.Profile, Q.lookup(t, j), Q.lookup(p, U32.shr(j)), Q.next_lookup(j, h, t)) : {_ == v : P.Profile}
      %Equal.sym(Q.Ranks, p, frozen(before(q), d, a, b, s, m), subtree(h, q, d, bit, k, s, m)) : {Q.lookup(_, U32.shr(j)) == v : P.Profile}
      lookup(d, before(q), a, b, s, m, U32.shr(j))

def read(+s: D.Layout, +m: A.Snapshot, +j: U32) ->
    {Q.lookup(all(s, m), j) == value(s, D.slot_address(s, Key.small(j)), sort(s), m) : P.Profile}:
  match s:
    case D.Layout{_, _, +w}:
      %Equal.sym(Key.Key, D.slot_address(s, Key.small(j)), D.address(s, Key.small(j)), D.addressed(s, Key.small(j))) : {Q.lookup(all(s, m), j) == value(s, _, sort(s), m) : P.Profile}
      lookup(w, 18n, Key.one(), Key.zero(), s, m, j)

def descended(+h: Bool, +q: Nat, +d: Nat, +bit: Key.Key, +k: Key.Key, +s: D.Layout, +m: A.Snapshot, +t: Q.Ranks,
              eq: {t == frozen(q, 1n+d, bit, k, s, m) : Q.Ranks}) ->
    {Q.child(h, t) == frozen(before(q), d, Key.double(bit), T.next_prefix(h, bit, k), s, m) : Q.Ranks}:
  %Equal.sym(Q.Ranks, t, frozen(q, 1n+d, bit, k, s, m), eq) :
    {Q.child(h, _) == frozen(before(q), d, Key.double(bit), T.next_prefix(h, bit, k), s, m) : Q.Ranks}
  subtree(h, q, d, bit, k, s, m)
