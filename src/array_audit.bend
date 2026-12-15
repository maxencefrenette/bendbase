import Base
import ./graph_release.bend as Release
import ./kvk_move.bend as Move
import ./king_safety.bend as K
import ./square_range.bend as Range
import ./array_image.bend as A
import ./array_profiles.bend as V
import ./table_address.bend as Key
import ./four_man_layers.bend as G
import ./graph_profiles.bend as Q
import ./clock_profile.bend as P

# Traverse the move graph once, checking each profile against the
# equation for its vertex as it is copied out of the linear array.
type Report is Data:
  Audited{ok: Bool, table: Q.Ranks}

def ranks(t: Report) -> Q.Ranks:
  match t:
    case Audited{_, r}: r

def passed(t: Report) -> Bool:
  match t:
    case Audited{ok, _}: ok

def accept(p: P.Profile, status: Array<U32> & Bool) -> Array<U32> & Report:
  (a, ok) = status
  (a, Audited{ok, Q.Rank{p}})

def leaf(w: Nat, g: G.Graph, v: V.State) -> Array<U32> & Report:
  (a, +p) = v
  accept(p, V.check(w, g, p, a))

def interior(g: G.Graph) -> Bool:
  match g:
    case G.Vertex{_, _, _}: False{}
    case _: True{}

def valid(on: Bool, l: Report) -> Report:
  match l:
    case Audited{ok, t}: Audited{on && ok, t}

def join(l: Report, r: Report) -> Report:
  match l r:
    case Audited{a, x} Audited{b, y}: Audited{a && b, Q.join(x, y)}

def State() -> Type: Array<U32> & Maybe<&2, Report>

def start(a: Array<U32>) -> State: (a, None{})

def left(on: Bool, done: Array<U32> & Report) -> State:
  (a, t) = done
  (a, Some{valid(on, t)})

def joined(l: Maybe<&2, Report>, right: Array<U32> & Report) -> Array<U32> & Report:
  match l:
    case None{}: right
    case Some{t}:
      (a, r) = right
      (a, join(t, r))

# Split the node once. Separate left and right queries would retain
# the whole graph across each of the two recursive calls.
def walk(n: Nat, +w: Nat, +bit: Key.Key, +k: Key.Key, g: G.Graph, state: State) -> Array<U32> & Report:
  match n g:
    case 0n _:
      (a, prev) = state
      joined(prev, leaf(w, g, V.fetch(a, V.location(w, k))))
    case 1n++d G.Partition{u, v}:
      (a, prev) = state
      +next = Key.double(bit)
      +j = Key.combine(k, bit)
      l = walk(d, w, next, k, u, start(a))
      joined(prev, walk(d, w, next, j, v, left(True{}, l)))
    case 1n++d G.Vertex{_, _, _}:
      (a, prev) = state
      +next = Key.double(bit)
      +j = Key.combine(k, bit)
      l = walk(d, w, next, k, G.Outside{}, start(a))
      joined(prev, walk(d, w, next, j, G.Outside{}, left(False{}, l)))
    case 1n++d G.Outside{}:
      (a, prev) = state
      +next = Key.double(bit)
      +j = Key.combine(k, bit)
      l = walk(d, w, next, k, G.Outside{}, start(a))
      joined(prev, walk(d, w, next, j, G.Outside{}, left(True{}, l)))

def branch(+d: Nat, +w: Nat, +bit: Key.Key, +k: Key.Key, +g: G.Graph, -a: Array<U32>, +prev: Maybe<&2, Report>) ->
    {walk(1n+d, w, bit, k, g, (a, prev)) ==
     joined(prev, walk(d, w, Key.double(bit), Key.combine(k, bit), G.subtree(True{}, g),
       left(interior(g), walk(d, w, Key.double(bit), k, G.subtree(False{}, g), start(a))))) : Array<U32> & Report}:
  match g:
    case G.Partition{_, _}: {==}
    case G.Vertex{_, _, _}: {==}
    case G.Outside{}: {==}

def finish(done: Array<U32> & Report) -> Report:
  (_, t) = done
  t

def split(copies: Nat, +w: Nat, n: Nat, +bit: Key.Key, +k: Key.Key, +g: G.Graph, arrays: Array<U32> & Array<U32>) -> Report:
  match copies n:
    case _ 0n:
      (a, _) = arrays
      finish(walk(0n, w, bit, k, g, start(a)))
    case 0n 1n++d:
      (a, b) = arrays
      +next = Key.double(bit)
      +j = Key.combine(k, bit)
      l r = walk(d, w, next, k, G.subtree(False{}, g), start(a)) walk(d, w, next, j, G.subtree(True{}, g), start(b))
      join(valid(interior(g), finish(l)), finish(r))
    case 1n++i 1n++d:
      (a, b) = arrays
      +next = Key.double(bit)
      +j = Key.combine(k, bit)
      l r = split(i, w, d, next, k, G.subtree(False{}, g), Array.clone(U32, a)) split(i, w, d, next, j, G.subtree(True{}, g), Array.clone(U32, b))
      join(valid(interior(g), l), r)

def run(+w: Nat, threads: Nat, g: G.Graph, a: Array<U32>) -> Report:
  match threads:
    case 0n: finish(walk(w, w, Key.one(), Key.zero(), g, start(a)))
    case 1n+i: split(i, w, w, Key.one(), Key.zero(), g, Array.clone(U32, a))

# In the reference calculation the complete trie is already available.
# The read-only snapshot gives every quiet edge the same profile as a
# lookup in that trie, including edges to a yet unvisited subtree.
def test(n: Nat, +w: Nat, +bit: Key.Key, +k: Key.Key, +g: G.Graph, +m: A.Snapshot) -> Bool:
  match n:
    case 0n: Q.check(V.all(w, m), g, Q.Rank{V.value(w, m, k)})
    case 1n++d:
      +next = Key.double(bit)
      +j = Key.combine(k, bit)
      (interior(g) && test(d, w, next, k, G.subtree(False{}, g), m)) && test(d, w, next, j, G.subtree(True{}, g), m)

def spec(+n: Nat, +w: Nat, +bit: Key.Key, +k: Key.Key, +g: G.Graph, +m: A.Snapshot) -> Report:
  Audited{test(n, w, bit, k, g, m), V.tree(n, bit, k, w, m)}

def audited(+w: Nat, +bit: Key.Key, +k: Key.Key, +g: G.Graph, +m: A.Snapshot) ->
    {leaf(w, g, V.fetch(A.restore(m), V.location(w, k))) == (A.restore(m), spec(0n, w, bit, k, g, m)) : Array<U32> & Report}:
  +p = V.value(w, m, k)
  %Equal.sym(V.State, V.fetch(A.restore(m), V.location(w, k)), (A.restore(m), p), V.fetched(m, V.location(w, k))) :
    {leaf(w, g, _) == (A.restore(m), spec(0n, w, bit, k, g, m)) : Array<U32> & Report}
  Equal.cong(Array<U32> & Bool, Array<U32> & Report, v => accept(p, v), V.check(w, g, p, A.restore(m)),
    (A.restore(m), Q.check(V.all(w, m), g, Q.Rank{p})), V.checked(w, g, p, m))

def walked(+n: Nat, +w: Nat, +bit: Key.Key, +k: Key.Key, +g: G.Graph, +m: A.Snapshot, +prev: Maybe<&2, Report>) ->
    {walk(n, w, bit, k, g, (A.restore(m), prev)) == joined(prev, (A.restore(m), spec(n, w, bit, k, g, m))) : Array<U32> & Report}:
  match n:
    case 0n:
      Equal.cong(Array<U32> & Report, Array<U32> & Report, v => joined(prev, v), leaf(w, g, V.fetch(A.restore(m), V.location(w, k))),
        (A.restore(m), spec(n, w, bit, k, g, m)), audited(w, bit, k, g, m))
    case 1n++d:
      +next = Key.double(bit)
      +j = Key.combine(k, bit)
      +l = G.subtree(False{}, g)
      +r = G.subtree(True{}, g)
      +a = spec(d, w, next, k, l, m)
      +b = spec(d, w, next, j, r, m)
      +t = spec(n, w, bit, k, g, m)
      +ready = {Some{valid(interior(g), a)} : Maybe<&2, Report>}
      %Equal.sym(Array<U32> & Report, walk(n, w, bit, k, g, (A.restore(m), prev)),
        joined(prev, walk(d, w, next, j, r, left(interior(g), walk(d, w, next, k, l, start(A.restore(m)))))),
        branch(d, w, bit, k, g, A.restore(m), prev)) :
        {_ == joined(prev, (A.restore(m), t)) : Array<U32> & Report}
      %Equal.sym(Array<U32> & Report, walk(d, w, next, k, l, start(A.restore(m))), (A.restore(m), a), walked(d, w, next, k, l, m, None{})) :
        {joined(prev, walk(d, w, next, j, r, left(interior(g), _))) == joined(prev, (A.restore(m), t)) : Array<U32> & Report}
      Equal.cong(Array<U32> & Report, Array<U32> & Report, v => joined(prev, v), walk(d, w, next, j, r, (A.restore(m), ready)),
        joined(ready, (A.restore(m), b)), walked(d, w, next, j, r, m, ready))

def single(+n: Nat, +w: Nat, +bit: Key.Key, +k: Key.Key, +g: G.Graph, +m: A.Snapshot) ->
    {finish(walk(n, w, bit, k, g, start(A.restore(m)))) == spec(n, w, bit, k, g, m) : Report}:
  Equal.cong(Array<U32> & Report, Report, v => finish(v), walk(n, w, bit, k, g, start(A.restore(m))),
    (A.restore(m), spec(n, w, bit, k, g, m)), walked(n, w, bit, k, g, m, None{}))

def pair(+on: Bool, +l: Report, +r: Report, +a: Report, +b: Report, left: {l == a : Report}, right: {r == b : Report}) ->
    {join(valid(on, l), r) == join(valid(on, a), b) : Report}:
  %left : {join(valid(on, l), r) == join(valid(on, _), b) : Report}
  %right : {join(valid(on, l), r) == join(valid(on, l), _) : Report}
  {==}

def copy(+i: Nat, +w: Nat, +n: Nat, +bit: Key.Key, +k: Key.Key, +g: G.Graph, +m: A.Snapshot) ->
    {split(i, w, n, bit, k, g, Array.clone(U32, A.restore(m))) == split(i, w, n, bit, k, g, (A.restore(m), A.restore(m))) : Report}:
  Equal.cong(Array<U32> & Array<U32>, Report, xs => split(i, w, n, bit, k, g, xs),
    Array.clone(U32, A.restore(m)), (A.restore(m), A.restore(m)), A.copies(m))

def parallel(+copies: Nat, +w: Nat, +n: Nat, +bit: Key.Key, +k: Key.Key, +g: G.Graph, +m: A.Snapshot) ->
    {split(copies, w, n, bit, k, g, (A.restore(m), A.restore(m))) == spec(n, w, bit, k, g, m) : Report}:
  match copies n:
    case _ 0n: single(0n, w, bit, k, g, m)
    case 0n 1n++d:
      +next = Key.double(bit)
      +j = Key.combine(k, bit)
      +l = G.subtree(False{}, g)
      +r = G.subtree(True{}, g)
      pair(interior(g), finish(walk(d, w, next, k, l, start(A.restore(m)))), finish(walk(d, w, next, j, r, start(A.restore(m)))),
        spec(d, w, next, k, l, m), spec(d, w, next, j, r, m), single(d, w, next, k, l, m), single(d, w, next, j, r, m))
    case 1n++i 1n++d:
      +next = Key.double(bit)
      +j = Key.combine(k, bit)
      +l = G.subtree(False{}, g)
      +r = G.subtree(True{}, g)
      +x = split(i, w, d, next, k, l, Array.clone(U32, A.restore(m)))
      +y = split(i, w, d, next, j, r, Array.clone(U32, A.restore(m)))
      +a = spec(d, w, next, k, l, m)
      +b = spec(d, w, next, j, r, m)
      pair(interior(g), x, y, a, b,
        Equal.trans(Report, x, split(i, w, d, next, k, l, (A.restore(m), A.restore(m))), a, copy(i, w, d, next, k, l, m), parallel(i, w, d, next, k, l, m)),
        Equal.trans(Report, y, split(i, w, d, next, j, r, (A.restore(m), A.restore(m))), b, copy(i, w, d, next, j, r, m), parallel(i, w, d, next, j, r, m)))

def exact(+w: Nat, +threads: Nat, +g: G.Graph, +m: A.Snapshot) ->
    {run(w, threads, g, A.restore(m)) == spec(w, w, Key.one(), Key.zero(), g, m) : Report}:
  match threads:
    case 0n: single(w, w, Key.one(), Key.zero(), g, m)
    case 1n++i:
      Equal.trans(Report, run(w, threads, g, A.restore(m)), split(i, w, w, Key.one(), Key.zero(), g, (A.restore(m), A.restore(m))),
        spec(w, w, Key.one(), Key.zero(), g, m), copy(i, w, w, Key.one(), Key.zero(), g, m), parallel(i, w, w, Key.one(), Key.zero(), g, m))

def reference(+all: Q.Ranks, g: G.Graph, +t: Q.Ranks) -> Bool:
  match g:
    case G.Partition{l, r}:
      a b = reference(all, l, Q.child(False{}, t)) reference(all, r, Q.child(True{}, t))
      a && b
    case leaf: Q.check(all, leaf, t)

def empty(+all: Q.Ranks, +t: Q.Ranks, yes: {reference(all, G.Outside{}, t) == True{} : Bool}) ->
    {t == Q.Rank{P.Drawn{}} : Q.Ranks}:
  match t:
    case Q.Rank{P.Drawn{}}: {==}
    case Q.Rank{P.WinIn{_}}: Empty.absurd({t == Q.Rank{P.Drawn{}} : Q.Ranks}, Move.absurd_bool(yes))
    case Q.Rank{P.LossIn{_}}: Empty.absurd({t == Q.Rank{P.Drawn{}} : Q.Ranks}, Move.absurd_bool(yes))
    case Q.Branch{_, _}: Empty.absurd({t == Q.Rank{P.Drawn{}} : Q.Ranks}, Move.absurd_bool(yes))
    case Q.Quad{_, _, _, _}: Empty.absurd({t == Q.Rank{P.Drawn{}} : Q.Ranks}, Move.absurd_bool(yes))

def parent(+all: Q.Ranks, +g: G.Graph, +x: Q.Ranks, +y: Q.Ranks,
           valid: {interior(g) == True{} : Bool},
           left: {reference(all, G.subtree(False{}, g), x) == True{} : Bool}, right: {reference(all, G.subtree(True{}, g), y) == True{} : Bool}) ->
    {reference(all, g, Q.join(x, y)) == True{} : Bool}:
  match g:
    case G.Outside{}:
      +d = {Q.Rank{P.Drawn{}} : Q.Ranks}
      %Equal.sym(Q.Ranks, x, d, empty(all, x, left)) : {reference(all, g, Q.join(_, y)) == True{} : Bool}
      %Equal.sym(Q.Ranks, y, d, empty(all, y, right)) : {reference(all, g, Q.join(d, _)) == True{} : Bool}
      {==}
    case G.Vertex{_, _, _}: Empty.absurd({reference(all, g, Q.join(x, y)) == True{} : Bool}, Move.absurd_bool(valid))
    case G.Partition{+l, +r}:
      +t = Q.join(x, y)
      %Equal.sym(Q.Ranks, Q.child(False{}, t), x, V.joined(False{}, x, y)) :
        {reference(all, l, _) && reference(all, r, Q.child(True{}, t)) == True{} : Bool}
      %Equal.sym(Q.Ranks, Q.child(True{}, t), y, V.joined(True{}, x, y)) :
        {reference(all, l, x) && reference(all, r, _) == True{} : Bool}
      Range.holds(reference(all, l, x), reference(all, r, y), left, right)

def terminal(+all: Q.Ranks, +g: G.Graph, +p: P.Profile, ok: {Q.check(all, g, Q.Rank{p}) == True{} : Bool}) ->
    {reference(all, g, Q.Rank{p}) == True{} : Bool}:
  match g:
    case G.Outside{}: ok
    case G.Vertex{_, _, _}: ok
    case G.Partition{_, _}: Empty.absurd({reference(all, g, Q.Rank{p}) == True{} : Bool}, Move.absurd_bool(ok))

def sound(+n: Nat, +w: Nat, +bit: Key.Key, +k: Key.Key, +g: G.Graph, +m: A.Snapshot, +yes: {test(n, w, bit, k, g, m) == True{} : Bool}) ->
    {reference(V.all(w, m), g, V.tree(n, bit, k, w, m)) == True{} : Bool}:
  match n:
    case 0n: terminal(V.all(w, m), g, V.value(w, m, k), yes)
    case 1n++d:
      +next = Key.double(bit)
      +j = Key.combine(k, bit)
      +l = G.subtree(False{}, g)
      +r = G.subtree(True{}, g)
      +a = test(d, w, next, k, l, m)
      +b = test(d, w, next, j, r, m)
      +ok = K.and_left(interior(g) && a, b, yes)
      parent(V.all(w, m), g, V.tree(d, next, k, w, m), V.tree(d, next, j, w, m), K.and_left(interior(g), a, ok),
        sound(d, w, next, k, l, m, K.and_right(interior(g), a, ok)),
        sound(d, w, next, j, r, m, K.and_right(interior(g) && a, b, yes)))

# A rejected fast check can still use the ordinary trie checker. In
# either case callers get exactly the verdict of the reference check.
def confirm(g: G.Graph, t: Report) -> Report:
  match t:
    case Audited{True{}, r}: Audited{Release.batch(2n, g, True{}), r}
    case Audited{False{}, +r}: Audited{reference(r, g, r), r}

def evaluate(w: Nat, threads: Nat, +g: G.Graph, a: Array<U32>) -> Report:
  confirm(g, run(w, threads, g, a))

def Correct(+g: G.Graph, +r: Report) -> Data:
  {reference(ranks(r), g, ranks(r)) == passed(r) : Bool}

def confirmed(+ok: Bool, +w: Nat, +g: G.Graph, +m: A.Snapshot, yes: {test(w, w, Key.one(), Key.zero(), g, m) == ok : Bool}) ->
    Correct(g, confirm(g, Audited{ok, V.all(w, m)})):
  match ok:
    case True{}:
      +t = V.all(w, m)
      %Equal.sym(Bool, Release.batch(2n, g, True{}), True{}, Release.unchanged(2n, g, True{})) :
        {reference(t, g, t) == _ : Bool}
      sound(w, w, Key.one(), Key.zero(), g, m, yes)
    case False{}: {==}

def correct(+w: Nat, +threads: Nat, +g: G.Graph, -a: Array<U32>, saved: A.Saved(a)) ->
    Correct(g, evaluate(w, threads, g, a)):
  (+m, eq) = saved
  %Equal.sym(Array<U32>, a, A.restore(m), eq) : Correct(g, evaluate(w, threads, g, _))
  %Equal.sym(Report, run(w, threads, g, A.restore(m)), spec(w, w, Key.one(), Key.zero(), g, m), exact(w, threads, g, m)) :
    Correct(g, confirm(g, _))
  confirmed(test(w, w, Key.one(), Key.zero(), g, m), w, g, m, {==})
