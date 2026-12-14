import Base
import ../laws/laws.bend as L
import ./table_address.bend as A
import ./wdl_trie.bend as T
import ./four_man_graph.bend as D
import ./four_man_sparse_edges.bend as Edges
import ./four_man_layers.bend as G
import ./clock_profile.bend as P
import ./profile_table.bend as Q
import ./kvk_move.bend as Move
import ./king_safety.bend as K
import ./capture_tables.bend as Lower
import ./four_man_material.bend as M
import ./three_man_value.bend as V
import ./four_man_convergence.bend as F

type Ranks is Data:
  Rank{p: P.Profile}
  Branch{l: Ranks, r: Ranks}

def merge(eq: Bool, a: P.Profile, b: P.Profile) -> Ranks:
  match eq:
    case True{}: Rank{a}
    case False{}: Branch{Rank{a}, Rank{b}}

def join(l: Ranks, r: Ranks) -> Ranks:
  match l r:
    case Rank{+a} Rank{+b}: merge(Q.equal(a, b), a, b)
    case _ _: Branch{l, r}

def child(high: Bool, t: Ranks) -> Ranks:
  match high t:
    case _ Rank{p}: Rank{p}
    case False{} Branch{l, _}: l
    case True{} Branch{_, r}: r

def project(+n: Nat, t: Ranks) -> T.Table:
  match t:
    case Rank{p}: T.Uniform{P.value(n, p)}
    case Branch{l, r}:
      a b = project(n, l) project(n, r)
      T.join(a, b)

def choose_child(+high: Bool, +l: T.Table, +r: T.Table, ok: {T.child(False{}, T.join(l, r)) == l : T.Table} & {T.child(True{}, T.join(l, r)) == r : T.Table}) ->
    {T.child(high, T.join(l, r)) == T.child(high, T.Fork{l, r}) : T.Table}:
  match high:
    case False{}:
      (left, _) = ok
      left
    case True{}:
      (_, right) = ok
      right

def projected_child(+n: Nat, +high: Bool, +t: Ranks) -> {T.child(high, project(n, t)) == project(n, child(high, t)) : T.Table}:
  match high t:
    case _ Rank{_}: {==}
    case False{} Branch{+l, +r}: choose_child(False{}, project(n, l), project(n, r), T.joined(project(n, l), project(n, r)))
    case True{} Branch{+l, +r}: choose_child(True{}, project(n, l), project(n, r), T.joined(project(n, l), project(n, r)))

def bit(k: U32) -> Bool: A.odd(A.small(k))

def seek(t: Ranks, +k: U32, high: Bool) -> P.Profile:
  match t high:
    case Rank{p} _: p
    case Branch{l, _} False{}:
      +next = U32.shr(k)
      seek(l, next, bit(next))
    case Branch{_, r} True{}:
      +next = U32.shr(k)
      seek(r, next, bit(next))

def lookup(t: Ranks, +k: U32) -> P.Profile: seek(t, k, bit(k))

def branch_value(+n: Nat, +k: U32, +high: Bool, +l: Ranks, +r: Ranks,
    left: {T.read(project(n, l), A.small(U32.shr(k))) == P.value(n, lookup(l, U32.shr(k))) : L.WDL},
    right: {T.read(project(n, r), A.small(U32.shr(k))) == P.value(n, lookup(r, U32.shr(k))) : L.WDL}) ->
    {T.read(project(n, child(high, Branch{l, r})), A.small(U32.shr(k))) == P.value(n, seek(Branch{l, r}, k, high)) : L.WDL}:
  match high:
    case False{}: left
    case True{}: right

def lookup_exact(+n: Nat, +t: Ranks, +k: U32) -> {T.read(project(n, t), A.small(k)) == P.value(n, lookup(t, k)) : L.WDL}:
  match t:
    case Rank{_}: {==}
    case Branch{+l, +r}:
      +high = bit(k)
      +s = project(n, t)
      +a = A.small(k)
      %Equal.sym(L.WDL, T.read(s, a), T.read(T.child(high, s), A.half(a)), T.branch_read(a, s, high, {==})) :
        {_ == P.value(n, seek(Branch{l, r}, k, high)) : L.WDL}
      %Equal.sym(T.Table, T.child(high, s), project(n, child(high, t)), projected_child(n, high, t)) :
        {T.read(_, A.half(a)) == P.value(n, seek(Branch{l, r}, k, high)) : L.WDL}
      branch_value(n, k, high, l, r, lookup_exact(n, l, U32.shr(k)), lookup_exact(n, r, U32.shr(k)))

def add(+t: Ranks, k: U32, acc: P.Profile) -> P.Profile:
  P.better(acc, P.quiet(lookup(t, k)))

def best(+t: Ranks, xs: D.Edges, acc: P.Profile) -> P.Profile:
  match xs:
    case D.End{}: acc
    case D.Fixed{v, rest}: best(t, rest, P.better(acc, P.reset(v)))
    case D.Indexed{a, rest}: best(t, rest, add(t, a, acc))
    case D.TwoKeys{a, b, rest}: best(t, rest, add(t, b, add(t, a, acc)))
    case D.ThreeKeys{a, b, c, rest}: best(t, rest, add(t, c, add(t, b, add(t, a, acc))))
    case D.FourKeys{a, b, c, d, rest}: best(t, rest, add(t, d, add(t, c, add(t, b, add(t, a, acc)))))
    case _: P.Drawn{}

def supported(xs: D.Edges) -> Bool:
  match xs:
    case D.End{}: True{}
    case D.Fixed{_, t}: supported(t)
    case D.Indexed{_, t}: supported(t)
    case D.TwoKeys{_, _, t}: supported(t)
    case D.ThreeKeys{_, _, _, t}: supported(t)
    case D.FourKeys{_, _, _, _, t}: supported(t)
    case _: False{}

def result(t: Ranks, live: Bool, mate: Bool, xs: D.Edges) -> P.Profile:
  match live mate:
    case True{} _: best(t, xs, P.LossIn{0n})
    case False{} False{}: P.Drawn{}
    case False{} True{}: P.LossIn{0n}

def add_exact(+n: Nat, +t: Ranks, +k: U32, +acc: P.Profile) ->
    {D.small_score(project(n, t), k, P.value(1n+n, acc)) == P.value(1n+n, add(t, k, acc)) : L.WDL}:
  +p = lookup(t, k)
  +a = P.value(1n+n, acc)
  +s = project(n, t)
  +v = T.read(s, A.small(k))
  %Equal.sym(L.WDL, D.small_score(s, k, a), D.improve(s, A.small(k), a), D.small_score_exact(s, k, a)) :
    {_ == P.value(1n+n, add(t, k, acc)) : L.WDL}
  %Equal.sym(L.WDL, D.improve(s, A.small(k), a), L.better(a, L.flip(v)), D.improve_exact(s, A.small(k), a)) :
    {_ == P.value(1n+n, add(t, k, acc)) : L.WDL}
  %Equal.sym(L.WDL, v, P.value(n, p), lookup_exact(n, t, k)) : {L.better(a, L.flip(_)) == P.value(1n+n, add(t, k, acc)) : L.WDL}
  %P.waited(n, p) : {L.better(a, _) == P.value(1n+n, add(t, k, acc)) : L.WDL}
  P.best(1n+n, acc, P.quiet(p))

def reset_exact(+n: Nat, +acc: P.Profile, +v: L.WDL) ->
    {L.better(P.value(1n+n, acc), L.flip(v)) == P.value(1n+n, P.better(acc, P.reset(v))) : L.WDL}:
  %P.reset_value(n, v) : {L.better(P.value(1n+n, acc), _) == P.value(1n+n, P.better(acc, P.reset(v))) : L.WDL}
  P.best(1n+n, acc, P.reset(v))

def best_exact(+n: Nat, +h: Nat, +t: Ranks, +xs: D.Edges, +acc: P.Profile, ok: {supported(xs) == True{} : Bool}) ->
    {D.evaluate(n, h, project(n, t), xs, P.value(1n+n, acc)) == P.value(1n+n, best(t, xs, acc)) : L.WDL}:
  match xs:
    case D.End{}: {==}
    case D.Other{_, _, _}: Empty.absurd({D.evaluate(n, h, project(n, t), xs, P.value(1n+n, acc)) == P.value(1n+n, best(t, xs, acc)) : L.WDL}, Move.absurd_bool(ok))
    case D.Wide{_, _}: Empty.absurd({D.evaluate(n, h, project(n, t), xs, P.value(1n+n, acc)) == P.value(1n+n, best(t, xs, acc)) : L.WDL}, Move.absurd_bool(ok))
    case D.Fixed{+v, +rest}:
      %Equal.sym(L.WDL, L.better(P.value(1n+n, acc), L.flip(v)), P.value(1n+n, P.better(acc, P.reset(v))), reset_exact(n, acc, v)) :
        {D.evaluate(n, h, project(n, t), rest, _) == P.value(1n+n, best(t, xs, acc)) : L.WDL}
      best_exact(n, h, t, rest, P.better(acc, P.reset(v)), ok)
    case D.Indexed{+a, +rest}:
      %Equal.sym(L.WDL, D.small_score(project(n, t), a, P.value(1n+n, acc)), P.value(1n+n, add(t, a, acc)), add_exact(n, t, a, acc)) :
        {D.evaluate(n, h, project(n, t), rest, _) == P.value(1n+n, best(t, xs, acc)) : L.WDL}
      best_exact(n, h, t, rest, add(t, a, acc), ok)
    case D.TwoKeys{+a, +b, +rest}:
      %Equal.sym(L.WDL, D.small_score(project(n, t), a, P.value(1n+n, acc)), P.value(1n+n, add(t, a, acc)), add_exact(n, t, a, acc)) :
        {D.evaluate(n, h, project(n, t), rest, D.small_score(project(n, t), b, _)) == P.value(1n+n, best(t, xs, acc)) : L.WDL}
      %Equal.sym(L.WDL, D.small_score(project(n, t), b, P.value(1n+n, add(t, a, acc))), P.value(1n+n, add(t, b, add(t, a, acc))), add_exact(n, t, b, add(t, a, acc))) :
        {D.evaluate(n, h, project(n, t), rest, _) == P.value(1n+n, best(t, xs, acc)) : L.WDL}
      best_exact(n, h, t, rest, add(t, b, add(t, a, acc)), ok)
    case D.ThreeKeys{+a, +b, +c, +rest}:
      %Equal.sym(L.WDL, D.small_score(project(n, t), a, P.value(1n+n, acc)), P.value(1n+n, add(t, a, acc)), add_exact(n, t, a, acc)) :
        {D.evaluate(n, h, project(n, t), rest, D.small_score(project(n, t), c, D.small_score(project(n, t), b, _))) == P.value(1n+n, best(t, xs, acc)) : L.WDL}
      %Equal.sym(L.WDL, D.small_score(project(n, t), b, P.value(1n+n, add(t, a, acc))), P.value(1n+n, add(t, b, add(t, a, acc))), add_exact(n, t, b, add(t, a, acc))) :
        {D.evaluate(n, h, project(n, t), rest, D.small_score(project(n, t), c, _)) == P.value(1n+n, best(t, xs, acc)) : L.WDL}
      %Equal.sym(L.WDL, D.small_score(project(n, t), c, P.value(1n+n, add(t, b, add(t, a, acc)))), P.value(1n+n, add(t, c, add(t, b, add(t, a, acc)))), add_exact(n, t, c, add(t, b, add(t, a, acc)))) :
        {D.evaluate(n, h, project(n, t), rest, _) == P.value(1n+n, best(t, xs, acc)) : L.WDL}
      best_exact(n, h, t, rest, add(t, c, add(t, b, add(t, a, acc))), ok)
    case D.FourKeys{+a, +b, +c, +d, +rest}:
      %Equal.sym(L.WDL, D.small_score(project(n, t), a, P.value(1n+n, acc)), P.value(1n+n, add(t, a, acc)), add_exact(n, t, a, acc)) :
        {D.evaluate(n, h, project(n, t), rest, D.small_score(project(n, t), d, D.small_score(project(n, t), c, D.small_score(project(n, t), b, _)))) == P.value(1n+n, best(t, xs, acc)) : L.WDL}
      %Equal.sym(L.WDL, D.small_score(project(n, t), b, P.value(1n+n, add(t, a, acc))), P.value(1n+n, add(t, b, add(t, a, acc))), add_exact(n, t, b, add(t, a, acc))) :
        {D.evaluate(n, h, project(n, t), rest, D.small_score(project(n, t), d, D.small_score(project(n, t), c, _))) == P.value(1n+n, best(t, xs, acc)) : L.WDL}
      %Equal.sym(L.WDL, D.small_score(project(n, t), c, P.value(1n+n, add(t, b, add(t, a, acc)))), P.value(1n+n, add(t, c, add(t, b, add(t, a, acc)))), add_exact(n, t, c, add(t, b, add(t, a, acc)))) :
        {D.evaluate(n, h, project(n, t), rest, D.small_score(project(n, t), d, _)) == P.value(1n+n, best(t, xs, acc)) : L.WDL}
      %Equal.sym(L.WDL, D.small_score(project(n, t), d, P.value(1n+n, add(t, c, add(t, b, add(t, a, acc))))), P.value(1n+n, add(t, d, add(t, c, add(t, b, add(t, a, acc))))), add_exact(n, t, d, add(t, c, add(t, b, add(t, a, acc))))) :
        {D.evaluate(n, h, project(n, t), rest, _) == P.value(1n+n, best(t, xs, acc)) : L.WDL}
      best_exact(n, h, t, rest, add(t, d, add(t, c, add(t, b, add(t, a, acc)))), ok)

def node_exact(+n: Nat, +h: Nat, +t: Ranks, +live: Bool, +mate: Bool, +xs: D.Edges,
    below: {Nat.is_lt(h, 100n) == True{} : Bool}, ok: {supported(xs) == True{} : Bool}) ->
    {G.node(1n+n, h, project(n, t), live, mate, xs) == P.value(1n+n, result(t, live, mate, xs)) : L.WDL}:
  match live mate:
    case True{} _: best_exact(n, h, t, xs, P.LossIn{0n}, ok)
    case False{} False{}:
      %Equal.sym(Bool, Nat.is_lt(h, 100n), True{}, below) : {V.terminal_value(_, False{}) == L.Draw{} : L.WDL}
      {==}
    case False{} True{}:
      %Equal.sym(Bool, Nat.is_lt(h, 100n), True{}, below) : {V.terminal_value(_, True{}) == L.Loss{} : L.WDL}
      {==}

def check(+all: Ranks, g: G.Graph, t: Ranks) -> Bool:
  match g t:
    case G.Outside{} Rank{P.Drawn{}}: True{}
    case G.Vertex{+live, +mate, +xs} Rank{p}: supported(xs) && Q.equal(p, result(all, live, mate, xs))
    case _ _: False{}

def checked_node(+n: Nat, +h: Nat, +all: Ranks, +g: G.Graph, +t: Ranks, +below: {Nat.is_lt(h, 100n) == True{} : Bool},
    +ok: {check(all, g, t) == True{} : Bool}) -> {G.sweep(1n+n, h, project(n, all), g) == project(1n+n, t) : T.Table}:
  match g t:
    case G.Vertex{+live, +mate, +xs} Rank{+p}:
      +score = result(all, live, mate, xs)
      +same = Q.equal(p, score)
      %Equal.sym(P.Profile, p, score, Q.equal_sound(p, score, K.and_right(supported(xs), same, ok))) :
        {G.sweep(1n+n, h, project(n, all), g) == T.Uniform{P.value(1n+n, _)} : T.Table}
      Equal.cong(L.WDL, T.Table, v => T.Uniform{v}, G.node(1n+n, h, project(n, all), live, mate, xs), P.value(1n+n, score),
        node_exact(n, h, all, live, mate, xs, below, K.and_left(supported(xs), same, ok)))
    case G.Outside{} Rank{P.Drawn{}}: {==}
    case G.Outside{} Rank{P.LossIn{_}}: Empty.absurd({G.sweep(1n+n, h, project(n, all), g) == project(1n+n, t) : T.Table}, Move.absurd_bool(ok))
    case G.Outside{} Rank{P.WinIn{_}}: Empty.absurd({G.sweep(1n+n, h, project(n, all), g) == project(1n+n, t) : T.Table}, Move.absurd_bool(ok))
    case G.Outside{} Branch{_, _}: Empty.absurd({G.sweep(1n+n, h, project(n, all), g) == project(1n+n, t) : T.Table}, Move.absurd_bool(ok))
    case G.Vertex{_, _, _} Branch{_, _}: Empty.absurd({G.sweep(1n+n, h, project(n, all), g) == project(1n+n, t) : T.Table}, Move.absurd_bool(ok))
    case G.Partition{_, _} _: Empty.absurd({G.sweep(1n+n, h, project(n, all), g) == project(1n+n, t) : T.Table}, Move.absurd_bool(ok))

def repeat(+v: L.WDL) -> {T.join(T.Uniform{v}, T.Uniform{v}) == T.Uniform{v} : T.Table}:
  match v:
    case L.Win{}: {==}
    case L.Loss{}: {==}
    case L.Draw{}: {==}

def children(+n: Nat, +t: Ranks) -> {T.join(project(n, child(False{}, t)), project(n, child(True{}, t))) == project(n, t) : T.Table}:
  match t:
    case Rank{+p}: repeat(P.value(n, p))
    case Branch{_, _}: {==}

def zero(+t: Ranks) -> {project(0n, t) == T.Uniform{L.Draw{}} : T.Table}:
  match t:
    case Rank{+p}: Equal.cong(L.WDL, T.Table, v => T.Uniform{v}, P.value(0n, p), L.Draw{}, P.zero(p))
    case Branch{+l, +r}:
      %Equal.sym(T.Table, project(0n, l), T.Uniform{L.Draw{}}, zero(l)) : {T.join(_, project(0n, r)) == T.Uniform{L.Draw{}} : T.Table}
      %Equal.sym(T.Table, project(0n, r), T.Uniform{L.Draw{}}, zero(r)) : {T.join(T.Uniform{L.Draw{}}, _) == T.Uniform{L.Draw{}} : T.Table}
      {==}

# Recreate only the current vertex. The move equations need the frozen ranks
# and the lower material, so the move graph can be released after the queue.
def verify(n: Nat, +stride: A.Key, +prefix: A.Key, +s: D.Layout, +cache: Lower.Cache, +all: Ranks, +t: Ranks) -> Bool:
  match n:
    case 0n: check(all, G.vertex(s, cache, prefix, Edges.enabled(s, prefix)), t)
    case 1n++d:
      +next = A.double(stride)
      l r = verify(d, next, prefix, s, cache, all, child(False{}, t)) verify(d, next, A.combine(prefix, stride), s, cache, all, child(True{}, t))
      l && r

def verified_step(+n: Nat, +stride: A.Key, +prefix: A.Key, +s: D.Layout, +cache: Lower.Cache, +all: Ranks, +t: Ranks,
    +f: Nat, +h: Nat, +below: {Nat.is_lt(h, 100n) == True{} : Bool}, +ok: {verify(n, stride, prefix, s, cache, all, t) == True{} : Bool}) ->
    {G.sweep(1n+f, h, project(f, all), G.graph(n, stride, prefix, s, cache)) == project(1n+f, t) : T.Table}:
  match n:
    case 0n: checked_node(f, h, all, G.vertex(s, cache, prefix, Edges.enabled(s, prefix)), t, below, ok)
    case 1n++d:
      +next = A.double(stride)
      +right = A.combine(prefix, stride)
      +l = G.graph(d, next, prefix, s, cache)
      +r = G.graph(d, next, right, s, cache)
      +prev = project(f, all)
      +a = child(False{}, t)
      +b = child(True{}, t)
      +lhs = verify(d, next, prefix, s, cache, all, a)
      +rhs = verify(d, next, right, s, cache, all, b)
      %Equal.sym(T.Table, G.sweep(1n+f, h, prev, G.partition(l, r)), T.join(G.sweep(1n+f, h, prev, l), G.sweep(1n+f, h, prev, r)), G.partition_sweep(1n+f, h, prev, l, r)) :
        {_ == project(1n+f, t) : T.Table}
      %Equal.sym(T.Table, G.sweep(1n+f, h, prev, l), project(1n+f, a), verified_step(d, next, prefix, s, cache, all, a, f, h, below, K.and_left(lhs, rhs, ok))) :
        {T.join(_, G.sweep(1n+f, h, prev, r)) == project(1n+f, t) : T.Table}
      %Equal.sym(T.Table, G.sweep(1n+f, h, prev, r), project(1n+f, b), verified_step(d, next, right, s, cache, all, b, f, h, below, K.and_right(lhs, rhs, ok))) :
        {T.join(project(1n+f, a), _) == project(1n+f, t) : T.Table}
      children(1n+f, t)

def valid(+n: Nat, +h: Nat, +width: Nat, +pair: M.Pairing, +owner: Bool, +cache: Lower.Cache, +t: Ranks,
    +fits: {F.horizon(n, h) == True{} : Bool},
    +ok: {verify(width, A.one(), A.zero(), D.Layout{pair, owner, width}, cache, t, t) == True{} : Bool}, +base: Lower.Good(cache)) ->
    D.Valid(D.Layout{pair, owner, width}, n, h, project(n, t)):
  match n:
    case 0n:
      +s = {D.Layout{pair, owner, width} : D.Layout}
      +g = G.graph(width, A.one(), A.zero(), s, cache)
      %Equal.sym(T.Table, project(0n, t), T.Uniform{L.Draw{}}, zero(t)) : D.Valid(s, 0n, h, _)
      %F.boundary(h, g, G.not_true(Nat.is_lt(h, 100n), fits)) : D.Valid(s, 0n, h, _)
      G.iterated(0n, h, width, pair, owner, cache, base)
    case 1n++j:
      +s = {D.Layout{pair, owner, width} : D.Layout}
      +below = Nat.is_lt(h, 100n)
      +tail = F.horizon(j, 1n+h)
      %verified_step(width, A.one(), A.zero(), s, cache, t, t, j, h, K.and_left(below, tail, fits), ok) : D.Valid(s, 1n+j, h, _)
      G.swept(width, A.one(), A.zero(), s, cache, 1n+j, h, project(j, t), valid(j, 1n+h, width, pair, owner, cache, t, K.and_right(below, tail, fits), ok, base), base)
