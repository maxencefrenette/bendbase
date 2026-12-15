import Base
import ./small_address.bend as Short
import ./array_image.bend as A
import ./table_address.bend as Key
import ./wdl_trie.bend as T
import ./four_man_graph.bend as D
import ./four_man_layers.bend as G
import ./retrograde.bend as R
import ./retrograde_masks.bend as Mask
import ./graph_profiles.bend as Q
import ./clock_profile.bend as P
import ./profile_table.bend as Match

# A proposed solution has one label per representative. The checker reads
# quiet successors directly from the solver's array while it visits the
# graph. The equivalent profile trie below is only needed in the proof.
def location(w: Nat, k: Key.Key) -> U32:
  match w:
    case 19n: Mask.plane(Key.low(k))
    case _: Key.low(k)

def value(w: Nat, m: A.Snapshot, k: Key.Key) -> P.Profile:
  R.profile(A.read(m, location(w, k)))

def fetch(a: Array<U32>, i: U32) -> Array<U32> & P.Profile:
  R.decoded(a[i])

def fetched(+m: A.Snapshot, +i: U32) ->
    {fetch(A.restore(m), i) == (A.restore(m), R.profile(A.read(m, i))) : Array<U32> & P.Profile}:
  Equal.cong(Array<U32> & U32, Array<U32> & P.Profile, v => R.decoded(v),
    Array.get(U32, A.restore(m), i), (A.restore(m), A.read(m, i)), A.exact(m, i))

def tree(n: Nat, +bit: Key.Key, +prefix: Key.Key, +w: Nat, +m: A.Snapshot) -> Q.Ranks:
  match n:
    case 0n: Q.Rank{value(w, m, prefix)}
    case 1n++d:
      +next = Key.double(bit)
      Q.join(tree(d, next, prefix, w, m), tree(d, next, Key.combine(prefix, bit), w, m))

def all(+w: Nat, m: A.Snapshot) -> Q.Ranks:
  tree(w, Key.one(), Key.zero(), w, m)

def merged(+h: Bool, +eq: Bool, +x: P.Profile, +y: P.Profile, yes: {Match.equal(x, y) == eq : Bool}) ->
    {Q.child(h, Q.merge(eq, x, y)) == Q.child(h, Q.Branch{Q.Rank{x}, Q.Rank{y}}) : Q.Ranks}:
  match h eq:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}:
      Equal.cong(P.Profile, Q.Ranks, p => Q.Rank{p}, x, y, Match.equal_sound(x, y, yes))

def joined(+h: Bool, +l: Q.Ranks, +r: Q.Ranks) ->
    {Q.child(h, Q.join(l, r)) == Q.child(h, Q.Branch{l, r}) : Q.Ranks}:
  match l r:
    case Q.Rank{+x} Q.Rank{+y}: merged(h, Match.equal(x, y), x, y, {==})
    case Q.Rank{_} Q.Branch{_, _}: {==}
    case Q.Rank{_} Q.Quad{_, _, _, _}: {==}
    case Q.Branch{_, _} _: {==}
    case Q.Quad{_, _, _, _} _: {==}

def subtree(+h: Bool, +d: Nat, +bit: Key.Key, +k: Key.Key, +w: Nat, +m: A.Snapshot) ->
    {Q.child(h, tree(1n+d, bit, k, w, m)) == tree(d, Key.double(bit), T.next_prefix(h, bit, k), w, m) : Q.Ranks}:
  match h:
    case False{}: joined(h, tree(d, Key.double(bit), k, w, m), tree(d, Key.double(bit), Key.combine(k, bit), w, m))
    case True{}: joined(h, tree(d, Key.double(bit), k, w, m), tree(d, Key.double(bit), Key.combine(k, bit), w, m))

def lookup(+n: Nat, +bit: Key.Key, +k: Key.Key, +w: Nat, +m: A.Snapshot, +j: U32) ->
    {Q.lookup(tree(n, bit, k, w, m), j) == value(w, m, T.address(n, bit, k, Key.small(j))) : P.Profile}:
  match n:
    case 0n: {==}
    case 1n++d:
      +t = tree(n, bit, k, w, m)
      +v = value(w, m, T.address(n, bit, k, Key.small(j)))
      +h = Q.bit(j)
      +p = Q.child(h, t)
      +a = Key.double(bit)
      +b = T.next_prefix(h, bit, k)
      %Equal.sym(P.Profile, Q.lookup(t, j), Q.lookup(p, U32.shr(j)), Q.next_lookup(j, h, t)) : {_ == v : P.Profile}
      %Equal.sym(Q.Ranks, p, tree(d, a, b, w, m), subtree(h, d, bit, k, w, m)) : {Q.lookup(_, U32.shr(j)) == v : P.Profile}
      lookup(d, a, b, w, m, U32.shr(j))

def address(w: Nat, j: U32) -> Key.Key:
  Short.address(w, j)

def read(+w: Nat, j: U32, a: Array<U32>) -> Array<U32> & P.Profile:
  fetch(a, location(w, address(w, j)))

def read_exact(+w: Nat, +j: U32, +m: A.Snapshot) ->
    {read(w, j, A.restore(m)) == (A.restore(m), Q.lookup(all(w, m), j)) : Array<U32> & P.Profile}:
  +k = T.address(w, Key.one(), Key.zero(), Key.small(j))
  %Equal.sym(P.Profile, Q.lookup(all(w, m), j), value(w, m, k), lookup(w, Key.one(), Key.zero(), w, m, j)) :
    {read(w, j, A.restore(m)) == (A.restore(m), _) : Array<U32> & P.Profile}
  %Short.exact(w, j) : {read(w, j, A.restore(m)) == (A.restore(m), value(w, m, _)) : Array<U32> & P.Profile}
  fetched(m, location(w, address(w, j)))

def State() -> Type: Array<U32> & P.Profile

def advance(row: State, acc: P.Profile) -> State:
  (a, p) = row
  (a, P.better(acc, P.quiet(p)))

def push(w: Nat, j: U32, a: Array<U32>, acc: P.Profile) -> State:
  match acc:
    case P.WinIn{0n}: (a, acc)
    case P.WinIn{1n}: (a, acc)
    case _: advance(read(w, j, a), acc)

def add(w: Nat, j: U32, state: State) -> State:
  (a, p) = state
  push(w, j, a, p)

def advanced(+w: Nat, +j: U32, +m: A.Snapshot, +p: P.Profile) ->
    {advance(read(w, j, A.restore(m)), p) == (A.restore(m), Q.add(all(w, m), j, p)) : State}:
  +t = all(w, m)
  %Q.added(t, j, p) : {advance(read(w, j, A.restore(m)), p) == (A.restore(m), _) : State}
  Equal.cong(State, State, v => advance(v, p), read(w, j, A.restore(m)), (A.restore(m), Q.lookup(t, j)), read_exact(w, j, m))

def pushed(+w: Nat, +j: U32, +m: A.Snapshot, +p: P.Profile) ->
    {push(w, j, A.restore(m), p) == (A.restore(m), Q.add(all(w, m), j, p)) : State}:
  match p:
    case P.WinIn{0n}: {==}
    case P.WinIn{1n}: {==}
    case P.WinIn{2n+_}: advanced(w, j, m, p)
    case P.LossIn{_}: advanced(w, j, m, p)
    case P.Drawn{}: advanced(w, j, m, p)

def added(+w: Nat, +j: U32, +m: A.Snapshot, +p: P.Profile, -v: State, eq: {v == (A.restore(m), p) : State}) ->
    {add(w, j, v) == (A.restore(m), Q.add(all(w, m), j, p)) : State}:
  %Equal.sym(State, v, (A.restore(m), p), eq) : {add(w, j, _) == (A.restore(m), Q.add(all(w, m), j, p)) : State}
  pushed(w, j, m, p)

def fixed(v: P.Profile, state: State) -> State:
  (a, p) = state
  (a, P.better(p, v))

def compare(ok: Bool, expected: P.Profile, state: State) -> Array<U32> & Bool:
  (a, p) = state
  (a, ok && Match.equal(expected, p))

def best(+w: Nat, xs: D.Edges, expected: P.Profile, state: State) -> Array<U32> & Bool:
  match xs:
    case D.End{}: compare(True{}, expected, state)
    case D.Fixed{v, t}: best(w, t, expected, fixed(P.reset(v), state))
    case D.Indexed{a, t}: best(w, t, expected, add(w, a, state))
    case D.TwoKeys{a, b, t}: best(w, t, expected, add(w, b, add(w, a, state)))
    case D.ThreeKeys{a, b, c, t}: best(w, t, expected, add(w, c, add(w, b, add(w, a, state))))
    case D.FourKeys{a, b, c, d, t}: best(w, t, expected, add(w, d, add(w, c, add(w, b, add(w, a, state)))))
    case _: compare(False{}, expected, state)

def best_exact(+w: Nat, +xs: D.Edges, +m: A.Snapshot, +expected: P.Profile, +p: P.Profile,
               -state: State, eq: {state == (A.restore(m), p) : State}) ->
    {best(w, xs, expected, state) == (A.restore(m), Q.accept(all(w, m), xs, p, expected)) : Array<U32> & Bool}:
  match xs:
    case D.End{}: Equal.cong(State, Array<U32> & Bool, v => compare(True{}, expected, v), state, (A.restore(m), p), eq)
    case D.Fixed{+v, +t}:
      +r = P.reset(v)
      best_exact(w, t, m, expected, P.better(p, r), fixed(r, state), Equal.cong(State, State, x => fixed(r, x), state, (A.restore(m), p), eq))
    case D.Indexed{+a, +t}:
      -v1 = add(w, a, state)
      +p1 = Q.add(all(w, m), a, p)
      e1 = added(w, a, m, p, state, eq)
      best_exact(w, t, m, expected, p1, v1, e1)
    case D.TwoKeys{+a, +b, +t}:
      -v1 = add(w, a, state)
      +p1 = Q.add(all(w, m), a, p)
      e1 = added(w, a, m, p, state, eq)
      -v2 = add(w, b, v1)
      +p2 = Q.add(all(w, m), b, p1)
      e2 = added(w, b, m, p1, v1, e1)
      best_exact(w, t, m, expected, p2, v2, e2)
    case D.ThreeKeys{+a, +b, +c, +t}:
      -v1 = add(w, a, state)
      +p1 = Q.add(all(w, m), a, p)
      e1 = added(w, a, m, p, state, eq)
      -v2 = add(w, b, v1)
      +p2 = Q.add(all(w, m), b, p1)
      e2 = added(w, b, m, p1, v1, e1)
      -v3 = add(w, c, v2)
      +p3 = Q.add(all(w, m), c, p2)
      e3 = added(w, c, m, p2, v2, e2)
      best_exact(w, t, m, expected, p3, v3, e3)
    case D.FourKeys{+a, +b, +c, +d, +t}:
      -v1 = add(w, a, state)
      +p1 = Q.add(all(w, m), a, p)
      e1 = added(w, a, m, p, state, eq)
      -v2 = add(w, b, v1)
      +p2 = Q.add(all(w, m), b, p1)
      e2 = added(w, b, m, p1, v1, e1)
      -v3 = add(w, c, v2)
      +p3 = Q.add(all(w, m), c, p2)
      e3 = added(w, c, m, p2, v2, e2)
      -v4 = add(w, d, v3)
      +p4 = Q.add(all(w, m), d, p3)
      e4 = added(w, d, m, p3, v3, e3)
      best_exact(w, t, m, expected, p4, v4, e4)
    case D.Wide{_, _}: Equal.cong(State, Array<U32> & Bool, v => compare(False{}, expected, v), state, (A.restore(m), p), eq)
    case D.Other{_, _, _}: Equal.cong(State, Array<U32> & Bool, v => compare(False{}, expected, v), state, (A.restore(m), p), eq)

def drawn(p: P.Profile) -> Bool:
  match p:
    case P.Drawn{}: True{}
    case _: False{}

def check(w: Nat, g: G.Graph, p: P.Profile, a: Array<U32>) -> Array<U32> & Bool:
  match g:
    case G.Vertex{True{}, _, xs}: best(w, xs, p, (a, P.LossIn{0n}))
    case G.Vertex{False{}, False{}, xs}: (a, Q.supported(xs) && Match.equal(p, P.Drawn{}))
    case G.Vertex{False{}, True{}, xs}: (a, Q.supported(xs) && Match.equal(p, P.LossIn{0n}))
    case G.Outside{}: (a, drawn(p))
    case G.Partition{_, _}: (a, False{})

def checked(+w: Nat, +g: G.Graph, +p: P.Profile, +m: A.Snapshot) ->
    {check(w, g, p, A.restore(m)) == (A.restore(m), Q.check(all(w, m), g, Q.Rank{p})) : Array<U32> & Bool}:
  match g p:
    case G.Vertex{True{}, _, +xs} _:
      best_exact(w, xs, m, p, P.LossIn{0n}, (A.restore(m), P.LossIn{0n}), {==})
    case G.Vertex{False{}, False{}, _} _: {==}
    case G.Vertex{False{}, True{}, _} _: {==}
    case G.Outside{} P.Drawn{}: {==}
    case G.Outside{} P.WinIn{_}: {==}
    case G.Outside{} P.LossIn{_}: {==}
    case G.Partition{_, _} _: {==}
