import Base
import ../laws/laws.bend as L
import ./table_address.bend as A
import ./wdl_trie.bend as T
import ./four_man_graph.bend as D
import ./four_man_layers.bend as G
import ./clock_profile.bend as P
import ./profile_table.bend as Q
import ./kvk_move.bend as Move
import ./king_safety.bend as K
import ./three_man_value.bend as V

type Ranks is Data:
  Rank{p: P.Profile}
  Branch{l: Ranks, r: Ranks}
  Quad{a: Ranks, b: Ranks, c: Ranks, d: Ranks}

# A proposed immediate win is worth checking for a single winning reset.
def immediate(t: Ranks) -> Bool:
  match t:
    case Rank{v}: Q.equal(v, P.WinIn{0n})
    case _: False{}

def merge(eq: Bool, a: P.Profile, b: P.Profile) -> Ranks:
  match eq:
    case True{}: Rank{a}
    case False{}: Branch{Rank{a}, Rank{b}}

def join(l: Ranks, r: Ranks) -> Ranks:
  match l r:
    case Rank{+a} Rank{+b}: merge(Q.equal(a, b), a, b)
    case _ _: Branch{l, r}

# Group adjacent branch levels so a quiet edge or a symmetry check
# can consume two address bits with one dependent memory read.
def grouped(l: Ranks, r: Ranks) -> Ranks:
  match l r:
    case Branch{a, b} Branch{c, d}: Quad{a, b, c, d}
    case _ _: Branch{l, r}

def prefix(low: Nat, t: Ranks) -> Ranks:
  match low t:
    case 1n++i Branch{l, r}:
      a b = prefix(i, l) prefix(i, r)
      grouped(a, b)
    case _ _: t

def child(high: Bool, t: Ranks) -> Ranks:
  match high t:
    case _ Rank{p}: Rank{p}
    case False{} Branch{l, _}: l
    case True{} Branch{_, r}: r
    case False{} Quad{a, b, _, _}: Branch{a, b}
    case True{} Quad{_, _, c, d}: Branch{c, d}

def project(+n: Nat, t: Ranks) -> T.Table:
  match t:
    case Rank{p}: T.Uniform{P.value(n, p)}
    case Branch{l, r}:
      a b = project(n, l) project(n, r)
      T.join(a, b)
    case Quad{a, b, c, d}:
      w x = project(n, a) project(n, b)
      y z = project(n, c) project(n, d)
      T.join(T.join(w, x), T.join(y, z))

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
    case +h Quad{+a, +b, +c, +d}:
      +l = project(n, Branch{a, b})
      +r = project(n, Branch{c, d})
      choose_child(h, l, r, T.joined(l, r))

def bit(k: U32) -> Bool: A.odd(A.small(k))

def dive(t: Ranks, +k: U32, high: Bool, +far: Bool) -> P.Profile:
  match t high far:
    case Rank{p} _ _: p
    case Branch{l, _} False{} _: dive(l, U32.shr(k), far, bit(U32.shr(U32.shr(k))))
    case Branch{_, r} True{} _: dive(r, U32.shr(k), far, bit(U32.shr(U32.shr(k))))
    case Quad{t, _, _, _} False{} False{}:
      +next = U32.shr(U32.shr(k))
      dive(t, next, bit(next), bit(U32.shr(next)))
    case Quad{_, t, _, _} False{} True{}:
      +next = U32.shr(U32.shr(k))
      dive(t, next, bit(next), bit(U32.shr(next)))
    case Quad{_, _, t, _} True{} False{}:
      +next = U32.shr(U32.shr(k))
      dive(t, next, bit(next), bit(U32.shr(next)))
    case Quad{_, _, _, t} True{} True{}:
      +next = U32.shr(U32.shr(k))
      dive(t, next, bit(next), bit(U32.shr(next)))

def seek(t: Ranks, +k: U32, high: Bool) -> P.Profile: dive(t, k, high, bit(U32.shr(k)))
def lookup(t: Ranks, +k: U32) -> P.Profile: seek(t, k, bit(k))

def dive_step(+t: Ranks, +k: U32, +high: Bool, +far: Bool) ->
    {dive(t, k, high, far) == seek(child(high, t), U32.shr(k), far) : P.Profile}:
  match t high far:
    case Rank{_} False{} _: {==}
    case Rank{_} True{} _: {==}
    case Branch{_, _} False{} _: {==}
    case Branch{_, _} True{} _: {==}
    case Quad{_, _, _, _} False{} False{}: {==}
    case Quad{_, _, _, _} False{} True{}: {==}
    case Quad{_, _, _, _} True{} False{}: {==}
    case Quad{_, _, _, _} True{} True{}: {==}

def next_lookup(+k: U32, +high: Bool, +t: Ranks) ->
    {seek(t, k, high) == lookup(child(high, t), U32.shr(k)) : P.Profile}:
  dive_step(t, k, high, bit(U32.shr(k)))

def Reads(+n: Nat, +t: Ranks, +k: U32) -> Data:
  {T.read(project(n, t), A.small(k)) == P.value(n, lookup(t, k)) : L.WDL}

def branch_value(+n: Nat, +t: Ranks, +k: U32, +high: Bool,
                 left: Reads(n, child(False{}, t), U32.shr(k)), right: Reads(n, child(True{}, t), U32.shr(k))) ->
    Reads(n, child(high, t), U32.shr(k)):
  match high:
    case False{}: left
    case True{}: right

def branch_read(+n: Nat, +t: Ranks, +k: U32,
                left: Reads(n, child(False{}, t), U32.shr(k)), right: Reads(n, child(True{}, t), U32.shr(k))) -> Reads(n, t, k):
  +high = bit(k)
  +s = project(n, t)
  +a = A.small(k)
  +sub = child(high, t)
  %Equal.sym(L.WDL, T.read(s, a), T.read(T.child(high, s), A.half(a)), T.branch_read(a, s, high, {==})) :
    {_ == P.value(n, lookup(t, k)) : L.WDL}
  %Equal.sym(T.Table, T.child(high, s), project(n, sub), projected_child(n, high, t)) :
    {T.read(_, A.half(a)) == P.value(n, lookup(t, k)) : L.WDL}
  %Equal.sym(P.Profile, lookup(t, k), lookup(sub, U32.shr(k)), next_lookup(k, high, t)) :
    {T.read(project(n, sub), A.half(a)) == P.value(n, _) : L.WDL}
  branch_value(n, t, k, high, left, right)

def lookup_exact(+n: Nat, +t: Ranks, +k: U32) -> Reads(n, t, k):
  match t:
    case Rank{_}: {==}
    case Branch{+l, +r}: branch_read(n, t, k, lookup_exact(n, l, U32.shr(k)), lookup_exact(n, r, U32.shr(k)))
    case Quad{+a, +b, +c, +d}:
      +j = U32.shr(k)
      +i = U32.shr(j)
      branch_read(n, t, k,
        branch_read(n, Branch{a, b}, j, lookup_exact(n, a, i), lookup_exact(n, b, i)),
        branch_read(n, Branch{c, d}, j, lookup_exact(n, c, i), lookup_exact(n, d, i)))

# Quiet successors cost at least one ply. Once we have a win
# in zero or one, only a zeroing move can improve the profile.
def add(t: Ranks, k: U32, acc: P.Profile) -> P.Profile:
  match acc:
    case P.WinIn{0n}: acc
    case P.WinIn{1n}: acc
    case _: P.better(acc, P.quiet(lookup(t, k)))

def optimal(+p: P.Profile) -> {P.better(P.WinIn{0n}, p) == P.WinIn{0n} : P.Profile}:
  match p:
    case P.WinIn{_}: {==}
    case P.LossIn{_}: {==}
    case P.Drawn{}: {==}

def next_best(+p: P.Profile) -> {P.better(P.WinIn{1n}, P.quiet(p)) == P.WinIn{1n} : P.Profile}:
  match p:
    case P.WinIn{_}: {==}
    case P.LossIn{_}: {==}
    case P.Drawn{}: {==}

def added(+t: Ranks, +k: U32, +acc: P.Profile) ->
    {P.better(acc, P.quiet(lookup(t, k))) == add(t, k, acc) : P.Profile}:
  match acc:
    case P.WinIn{0n}: optimal(P.quiet(lookup(t, k)))
    case P.WinIn{1n}: next_best(lookup(t, k))
    case P.WinIn{2n+_}: {==}
    case P.LossIn{_}: {==}
    case P.Drawn{}: {==}

def best(+t: Ranks, xs: D.Edges, acc: P.Profile) -> P.Profile:
  match xs:
    case D.End{}: acc
    case D.Fixed{v, rest}: best(t, rest, P.better(acc, P.reset(v)))
    case D.Indexed{a, rest}: best(t, rest, add(t, a, acc))
    case D.TwoKeys{a, b, rest}: best(t, rest, add(t, b, add(t, a, acc)))
    case D.ThreeKeys{a, b, c, rest}: best(t, rest, add(t, c, add(t, b, add(t, a, acc))))
    case D.FourKeys{a, b, c, d, rest}: best(t, rest, add(t, d, add(t, c, add(t, b, add(t, a, acc)))))
    case _: acc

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
  %added(t, k, acc) : {L.better(a, P.value(1n+n, P.quiet(p))) == P.value(1n+n, _) : L.WDL}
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
    case True{} _:
      best_exact(n, h, t, xs, P.LossIn{0n}, ok)
    case False{} False{}:
      %Equal.sym(Bool, Nat.is_lt(h, 100n), True{}, below) : {V.terminal_value(_, False{}) == L.Draw{} : L.WDL}
      {==}
    case False{} True{}:
      %Equal.sym(Bool, Nat.is_lt(h, 100n), True{}, below) : {V.terminal_value(_, True{}) == L.Loss{} : L.WDL}
      {==}

# Check the edge encoding in the same pass as the score. An edge
# outside the compact representation rejects the whole proposal.
def accept(+t: Ranks, xs: D.Edges, acc: P.Profile, expected: P.Profile) -> Bool:
  match xs:
    case D.End{}: Q.equal(expected, acc)
    case D.Fixed{v, rest}: accept(t, rest, P.better(acc, P.reset(v)), expected)
    case D.Indexed{a, rest}: accept(t, rest, add(t, a, acc), expected)
    case D.TwoKeys{a, b, rest}: accept(t, rest, add(t, b, add(t, a, acc)), expected)
    case D.ThreeKeys{a, b, c, rest}: accept(t, rest, add(t, c, add(t, b, add(t, a, acc))), expected)
    case D.FourKeys{a, b, c, d, rest}: accept(t, rest, add(t, d, add(t, c, add(t, b, add(t, a, acc)))), expected)
    case _: False{}

def accepted(+t: Ranks, +xs: D.Edges, +acc: P.Profile, +p: P.Profile) ->
    {accept(t, xs, acc, p) == (supported(xs) && Q.equal(p, best(t, xs, acc))) : Bool}:
  match xs:
    case D.End{}: {==}
    case D.Fixed{+v, +rest}: accepted(t, rest, P.better(acc, P.reset(v)), p)
    case D.Indexed{+a, +rest}: accepted(t, rest, add(t, a, acc), p)
    case D.TwoKeys{+a, +b, +rest}: accepted(t, rest, add(t, b, add(t, a, acc)), p)
    case D.ThreeKeys{+a, +b, +c, +rest}: accepted(t, rest, add(t, c, add(t, b, add(t, a, acc))), p)
    case D.FourKeys{+a, +b, +c, +d, +rest}: accepted(t, rest, add(t, d, add(t, c, add(t, b, add(t, a, acc)))), p)
    case D.Wide{_, _}: {==}
    case D.Other{_, _, _}: {==}

def verify(t: Ranks, live: Bool, mate: Bool, xs: D.Edges, p: P.Profile) -> Bool:
  match live mate:
    case True{} _: accept(t, xs, P.LossIn{0n}, p)
    case False{} False{}: supported(xs) && Q.equal(p, P.Drawn{})
    case False{} True{}: supported(xs) && Q.equal(p, P.LossIn{0n})

def verified(+t: Ranks, +live: Bool, +mate: Bool, +xs: D.Edges, +p: P.Profile) ->
    {verify(t, live, mate, xs, p) == (supported(xs) && Q.equal(p, result(t, live, mate, xs))) : Bool}:
  match live mate:
    case True{} _: accepted(t, xs, P.LossIn{0n}, p)
    case False{} False{}: {==}
    case False{} True{}: {==}

def check(+all: Ranks, g: G.Graph, t: Ranks) -> Bool:
  match g t:
    case G.Outside{} Rank{P.Drawn{}}: True{}
    case G.Vertex{live, mate, xs} Rank{p}: verify(all, live, mate, xs, p)
    case _ _: False{}

def checked_score(+t: Ranks, +live: Bool, +mate: Bool, +xs: D.Edges, +p: P.Profile,
                  yes: {verify(t, live, mate, xs, p) == True{} : Bool}) ->
    {supported(xs) && Q.equal(p, result(t, live, mate, xs)) == True{} : Bool}:
  %verified(t, live, mate, xs, p) : {_ == True{} : Bool}
  yes

def checked_node(+n: Nat, +h: Nat, +all: Ranks, +g: G.Graph, +t: Ranks, +below: {Nat.is_lt(h, 100n) == True{} : Bool},
    +ok: {check(all, g, t) == True{} : Bool}) -> {G.sweep(1n+n, h, project(n, all), g) == project(1n+n, t) : T.Table}:
  match g t:
    case G.Vertex{+live, +mate, +xs} Rank{+p}:
      +score = result(all, live, mate, xs)
      +same = Q.equal(p, score)
      +yes = checked_score(all, live, mate, xs, p, ok)
      %Equal.sym(P.Profile, p, score, Q.equal_sound(p, score, K.and_right(supported(xs), same, yes))) :
        {G.sweep(1n+n, h, project(n, all), g) == T.Uniform{P.value(1n+n, _)} : T.Table}
      Equal.cong(L.WDL, T.Table, v => T.Uniform{v}, G.node(1n+n, h, project(n, all), live, mate, xs), P.value(1n+n, score),
        node_exact(n, h, all, live, mate, xs, below, K.and_left(supported(xs), same, yes)))
    case G.Outside{} Rank{P.Drawn{}}: {==}
    case G.Outside{} Rank{P.LossIn{_}}: Empty.absurd({G.sweep(1n+n, h, project(n, all), g) == project(1n+n, t) : T.Table}, Move.absurd_bool(ok))
    case G.Outside{} Rank{P.WinIn{_}}: Empty.absurd({G.sweep(1n+n, h, project(n, all), g) == project(1n+n, t) : T.Table}, Move.absurd_bool(ok))
    case G.Outside{} Branch{_, _}: Empty.absurd({G.sweep(1n+n, h, project(n, all), g) == project(1n+n, t) : T.Table}, Move.absurd_bool(ok))
    case G.Outside{} Quad{_, _, _, _}: Empty.absurd({G.sweep(1n+n, h, project(n, all), g) == project(1n+n, t) : T.Table}, Move.absurd_bool(ok))
    case G.Vertex{_, _, _} Branch{_, _}: Empty.absurd({G.sweep(1n+n, h, project(n, all), g) == project(1n+n, t) : T.Table}, Move.absurd_bool(ok))
    case G.Vertex{_, _, _} Quad{_, _, _, _}: Empty.absurd({G.sweep(1n+n, h, project(n, all), g) == project(1n+n, t) : T.Table}, Move.absurd_bool(ok))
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
    case Quad{_, _, _, _}: {==}

def both_zero(+l: Ranks, +r: Ranks, x: {project(0n, l) == T.Uniform{L.Draw{}} : T.Table}, y: {project(0n, r) == T.Uniform{L.Draw{}} : T.Table}) ->
    {project(0n, Branch{l, r}) == T.Uniform{L.Draw{}} : T.Table}:
  %Equal.sym(T.Table, project(0n, l), T.Uniform{L.Draw{}}, x) : {T.join(_, project(0n, r)) == T.Uniform{L.Draw{}} : T.Table}
  %Equal.sym(T.Table, project(0n, r), T.Uniform{L.Draw{}}, y) : {T.join(T.Uniform{L.Draw{}}, _) == T.Uniform{L.Draw{}} : T.Table}
  {==}

def zero(+t: Ranks) -> {project(0n, t) == T.Uniform{L.Draw{}} : T.Table}:
  match t:
    case Rank{+p}: Equal.cong(L.WDL, T.Table, v => T.Uniform{v}, P.value(0n, p), L.Draw{}, P.zero(p))
    case Branch{+l, +r}: both_zero(l, r, zero(l), zero(r))
    case Quad{+a, +b, +c, +d}:
      both_zero(Branch{a, b}, Branch{c, d}, both_zero(a, b, zero(a), zero(b)), both_zero(c, d, zero(c), zero(d)))
