import Base
import ./small_address.bend as Short
import ./previous_mover.bend as PreviousMover
import ./pawn_sparse_cache.bend as Reset
import ./sparse_index.bend as X
import ./fixed_board.bend as Fixed
import ./fixed_target.bend as Check
import ./pawn_value.bend as V
import ./sparse_moves.bend as P
import ./pending_edges.bend as J
import ./four_man_graph.bend as Four
import ./three_man_index.bend as I
import ./three_man_graph.bend as G
import ./pawn_index.bend as Pawns
import ./pawn_graph.bend as D
import ./pawn_cache.bend as Cache
import ./table_address.bend as A
import ./table_layout.bend as Plane
import ./wdl_trie.bend as T
import ./pawn_sparse_index.bend as Z

def finished(cache: Cache.Stock, xs: J.Pending) -> Four.Edges:
  J.finish(~Cache.Stock, ~Reset.reset, cache, xs)

def indexed(+castle: Bool, +s: Pawns.Layout, +p: P.Child, k: A.Key, +a: A.Key, t: J.Pending) -> J.Pending:
  +q = Z.target(castle, s, a, 64)
  J.quiet(p, k, Check.usable(~V.legacy, Z.candidate(castle, s, a), q), Check.equal(p, q), t)

def permitted(+on: Bool, +q: Fixed.Target) ->
    {Check.usable(~V.legacy, on, q) == Z.permitted(on, P.sparse(q)) : Bool}:
  match on q:
    case False{} _: {==}
    case True{} Fixed.Target{_, _, _, _}: Check.usable_exact(~V.legacy, True{}, q)

def indexed_base(+castle: Bool, +s: Pawns.Layout, +p: P.Child, +k: A.Key, +a: A.Key, +cache: Cache.Stock, +rest: J.Pending) ->
    {finished(cache, indexed(castle, s, p, k, a, rest)) == D.quiet(P.expand(P.position(p)), k, Four.gate(Plane.candidate(Z.layout(castle, s), a), u => Plane.available(Z.layout(castle, s), a, Plane.position(Z.layout(castle, s), a, 64, 0n))), I.same_position(G.clocked(P.expand(P.position(p)), 0n), Plane.position(Z.layout(castle, s), a, 64, 0n)), finished(cache, rest)) : Four.Edges}:
  +l = Z.layout(castle, s)
  +q = Z.position(castle, s, a, 64)
  +on = Z.permitted(Z.candidate(castle, s, a), q)
  +v = finished(cache, indexed(castle, s, p, k, a, rest))
  +t = finished(cache, rest)
  %Z.decoded(castle, s, a, 64) : {v == D.quiet(P.expand(P.position(p)), k, Four.gate(Plane.candidate(l, a), u => Plane.available(l, a, _)), I.same_position(G.clocked(P.expand(P.position(p)), 0n), _), t) : Four.Edges}
  %Z.available(castle, s, a, q) : {v == D.quiet(P.expand(P.position(p)), k, _, I.same_position(G.clocked(P.expand(P.position(p)), 0n), P.expand(q)), t) : Four.Edges}
  %X.equal_exact(P.position(p), q) : {v == D.quiet(P.expand(P.position(p)), k, on, _, t) : Four.Edges}
  +b = Z.target(castle, s, a, 64)
  +use = Z.candidate(castle, s, a)
  %permitted(use, b) : {v == D.quiet(P.expand(P.position(p)), k, _, X.equal(P.position(p), q), t) : Four.Edges}
  %Check.equal_exact(p, b) : {v == D.quiet(P.expand(P.position(p)), k, Check.usable(~V.legacy, use, b), _, t) : Four.Edges}
  J.quiet_exact(~Cache.Stock, ~Reset.reset, cache, p, k, Check.usable(~V.legacy, use, b), Check.equal(p, b), rest)

def indexed_exact(+castle: Bool, +s: Pawns.Layout, +p: P.Child, +k: A.Key, +a: A.Key, +cache: Cache.Stock, +rest: J.Pending,
    ok: {PreviousMover.child(p) == True{} : Bool}) ->
    {finished(cache, indexed(castle, s, p, k, a, rest)) == D.quiet(P.expand(P.position(p)), k, Plane.enabled(Z.layout(castle, s), a), I.same_position(G.clocked(P.expand(P.position(p)), 0n), Plane.position(Z.layout(castle, s), a, 64, 0n)), finished(cache, rest)) : Four.Edges}:
  +v = P.expand(P.position(p))
  +l = Z.layout(castle, s)
  +q = Plane.position(l, a, 64, 0n)
  +t = finished(cache, rest)
  +same = I.same_position(G.clocked(v, 0n), q)
  +on = Plane.candidate(l, a)
  +inside = Plane.available(l, a, q)
  Equal.trans(Four.Edges, finished(cache, indexed(castle, s, p, k, a, rest)), D.quiet(v, k, Four.gate(on, u => inside), same, t),
    D.quiet(v, k, Plane.enabled(l, a), same, t), indexed_base(castle, s, p, k, a, cache, rest),
    J.permitted(p, k, q, on, inside, same, t, ok, {==}))

type Slice is Data:
  Slice{width: Nat, castle: Bool, layout: Pawns.Layout}

def edge(width: Nat, +castle: Bool, +s: Pawns.Layout, row: P.Row, t: J.Pending) -> J.Pending:
  match row:
    case P.Played{_, child, True{}}:
      +p = P.position(child)
      Four.Fixed{p, t}
    case P.Played{_, +child, False{}}:
      +k = Z.child_key(castle, s, child)
      indexed(castle, s, child, k, Short.clip(width, k), t)

def step(slice: Slice, row: P.Row, t: J.Pending) -> J.Pending:
  match slice:
    case Slice{w, c, s}: edge(w, c, s, row, t)

def pending(w: Nat, c: Bool, s: Pawns.Layout, xs: P.Rows) -> J.Pending:
  P.fold(~Slice, ~J.Pending, ~step, Slice{w, c, s}, xs, Four.End{})

def empty_exact(+w: Nat, +c: Bool, +s: Pawns.Layout, +xs: P.Rows) ->
    {J.empty(pending(w, c, s, xs)) == P.no_moves(xs) : Bool}:
  match xs:
    case Nil{}: {==}
    case P.Played{_, _, True{}} <> _: {==}
    case P.Played{_, +child, False{}} <> +rest:
      +k = Z.child_key(c, s, child)
      +a = Short.clip(w, k)
      +q = Z.target(c, s, a, 64)
      J.played(child, k, Check.usable(~V.legacy, Z.candidate(c, s, a), q), Check.equal(child, q), pending(w, c, s, rest))

def edges(w: Nat, c: Bool, s: Pawns.Layout, cache: Cache.Stock, xs: P.Rows) -> Four.Edges:
  finished(cache, pending(w, c, s, xs))

def exact(+width: Nat, +castle: Bool, +s: Pawns.Layout, +cache: Cache.Stock, +xs: P.Rows, safe: PreviousMover.All(xs)) ->
    {edges(width, castle, s, cache, xs) == D.edges(width, Z.layout(castle, s), cache, P.dense(xs)) : Four.Edges}:
  match xs:
    case Nil{}: {==}
    case P.Played{_, +child, True{}} <> +rest:
      (ok, good) = safe
      +p = P.position(child)
      %Reset.exact(cache, p, ok) : {edges(width, castle, s, cache, xs) == Four.Fixed{_, D.edges(width, Z.layout(castle, s), cache, P.dense(rest))} : Four.Edges}
      Equal.cong(Four.Edges, Four.Edges, t => Four.Fixed{Reset.reset(cache, p), t}, edges(width, castle, s, cache, rest), D.edges(width, Z.layout(castle, s), cache, P.dense(rest)), exact(width, castle, s, cache, rest, good))
    case P.Played{_, +child, False{}} <> +rest:
      (ok, good) = safe
      +p = P.position(child)
      +q = P.expand(p)
      +l = Z.layout(castle, s)
      +k = Z.child_key(castle, s, child)
      +a = T.address(width, A.one(), A.zero(), k)
      +t = edges(width, castle, s, cache, rest)
      %Equal.trans(A.Key, k, Z.key(castle, s, p), Plane.key(l, q), Z.child_exact(castle, s, child), Z.key_exact(castle, s, p)) : {edges(width, castle, s, cache, xs) == D.quiet(q, _, Plane.enabled(l, T.address(width, A.one(), A.zero(), _)), I.same_position(G.clocked(q, 0n), Plane.position(l, T.address(width, A.one(), A.zero(), _), 64, 0n)), D.edges(width, l, cache, P.dense(rest))) : Four.Edges}
      %exact(width, castle, s, cache, rest, good) : {edges(width, castle, s, cache, xs) == D.quiet(q, k, Plane.enabled(l, a), I.same_position(G.clocked(q, 0n), Plane.position(l, a, 64, 0n)), _) : Four.Edges}
      %Short.clipped(width, k) : {edges(width, castle, s, cache, xs) == D.quiet(q, k, Plane.enabled(l, _), I.same_position(G.clocked(q, 0n), Plane.position(l, _, 64, 0n)), t) : Four.Edges}
      indexed_exact(castle, s, child, k, Short.clip(width, k), cache, pending(width, castle, s, rest), ok)
