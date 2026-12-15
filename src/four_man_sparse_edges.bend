import Base
import ./previous_mover.bend as PreviousMover
import ./pending_edges.bend as J
import ./sparse_index.bend as X
import ./fixed_board.bend as Fixed
import ./fixed_target.bend as Check
import ../laws/move_rules.bend as C
import ./table_address.bend as A
import ./four_man_graph.bend as D
import ./four_man_index.bend as Index
import ./four_man_sparse_index.bend as I
import ./sparse_moves.bend as P
import ./sparse_board.bend as B
import ./castling.bend as Castle
import ./material_weight.bend as W
import ./three_man_index.bend as Three
import ./three_man_graph.bend as G
import ./capture_tables.bend as Lower

def target(s: D.Layout, k: A.Key) -> Fixed.Target:
  match s:
    case D.Layout{+pair, +owner, width}: I.target(pair, owner, Index.physical(width, pair, owner, A.low(k)))

def position(s: D.Layout, k: A.Key) -> P.Position: P.sparse(target(s, k))

def decoded(+s: D.Layout, +k: A.Key) -> {P.expand(position(s, k)) == D.position(s, k, 0n) : C.Position}:
  match s:
    case D.Layout{+pair, +owner, +width}: I.decoded(pair, owner, Index.physical(width, pair, owner, A.low(k)))

def key(s: D.Layout, p: P.Position) -> A.Key:
  match s:
    case D.Layout{+pair, owner, width}: A.small(Index.index(width, pair, owner, I.key(pair, p)))

def key_exact(+s: D.Layout, +p: P.Position) -> {key(s, p) == D.key(s, P.expand(p)) : A.Key}:
  match s:
    case D.Layout{+pair, +owner, +width}:
      Equal.cong(U32, A.Key, v => A.small(Index.index(width, pair, owner, v)), I.key(pair, p), Index.key(pair, P.expand(p)), I.key_exact(pair, p))

def child_key(s: D.Layout, p: P.Child) -> A.Key:
  match s:
    case D.Layout{+pair, owner, width}: A.small(Index.index(width, pair, owner, I.child_key(pair, p)))

def child_exact(+s: D.Layout, +p: P.Child) -> {child_key(s, p) == D.key(s, P.expand(P.position(p))) : A.Key}:
  match s:
    case D.Layout{+pair, +owner, +width}:
      %Equal.sym(U32, I.child_key(pair, p), I.key(pair, P.position(p)), I.child_exact(pair, p)) :
        {A.small(Index.index(width, pair, owner, _)) == D.key(s, P.expand(P.position(p))) : A.Key}
      key_exact(s, P.position(p))

def inside(p: P.Position) -> Bool: Check.inside(~W.single, p)

def inside_exact(+p: P.Position) -> {inside(p) == D.inside(P.expand(p)) : Bool}:
  match p:
    case P.Pos{+b, _, +r, _, _}:
      %I.weight_exact(b) : {inside(p) == Castle.on_board(r, B.expand(b)) && Bool.not(W.single(_)) : Bool}
      %I.castle_exact(r, b) : {inside(p) == _ && Bool.not(W.single(I.weight(b))) : Bool}
      {==}

def legal(+p: P.Position) -> Bool: inside(p) && PreviousMover.sparse(p)

def legal_exact(+p: P.Position) -> {legal(p) == D.allowed(P.expand(p)) : Bool}:
  %inside_exact(p) : {legal(p) == _ && PreviousMover.safe(P.expand(p)) : Bool}
  %PreviousMover.sparse_exact(p) : {legal(p) == inside(p) && _ : Bool}
  {==}

def usable(on: Bool, p: Unit -> P.Position) -> Bool:
  match on:
    case False{}: False{}
    case True{}: legal(p(Unit{}))

def usable_exact(+on: Bool, q: @u:Unit -> P.Position) ->
    {usable(on, q) == D.gate(on, u => D.allowed(P.expand(q(Unit{})))) : Bool}:
  match on:
    case False{}: {==}
    case True{}: legal_exact(q(Unit{}))

def enabled(+s: D.Layout, +k: A.Key) -> Bool:
  Check.active(~W.single, D.candidates(s, k), target(s, k))

def selected(+on: Bool, +q: Fixed.Target) ->
    {Check.active(~W.single, on, q) == usable(on, u => P.sparse(q)) : Bool}:
  match on:
    case False{}: {==}
    case True{}: Check.active_exact(~W.single, q)

def active(+s: D.Layout, +k: A.Key) ->
    {enabled(s, k) == usable(D.candidates(s, k), u => position(s, k)) : Bool}:
  selected(D.candidates(s, k), target(s, k))

def enabled_exact(+s: D.Layout, +k: A.Key) -> {enabled(s, k) == D.enabled(s, k) : Bool}:
  %decoded(s, k) : {enabled(s, k) == D.gate(D.candidates(s, k), u => D.allowed(_)) : Bool}
  %Equal.sym(Bool, enabled(s, k), usable(D.candidates(s, k), u => position(s, k)), active(s, k)) :
    {_ == D.gate(D.candidates(s, k), u => D.allowed(P.expand(position(s, k)))) : Bool}
  usable_exact(D.candidates(s, k), u => position(s, k))

def finished(cache: Lower.Cache, xs: J.Pending) -> D.Edges:
  J.finish(~Lower.Cache, ~Lower.sparse, cache, xs)

def allowed(+on: Bool, +p: P.Position) ->
    {on && inside(p) == D.gate(on, u => D.inside(P.expand(p))) : Bool}:
  match on:
    case False{}: {==}
    case True{}: inside_exact(p)

def indexed(+s: D.Layout, +q: P.Child, +k: A.Key, +a: A.Key, rest: J.Pending) -> J.Pending:
  +p = target(s, a)
  J.quiet(q, k, Check.usable(~W.single, D.candidates(s, a), p), Check.equal(q, p), rest)

def indexed_base(+s: D.Layout, +q: P.Child, +k: A.Key, +a: A.Key, +cache: Lower.Cache, +rest: J.Pending) ->
    {finished(cache, indexed(s, q, k, a, rest)) == D.quiet(P.expand(P.position(q)), k, D.gate(D.candidates(s, a), u => D.inside(D.position(s, a, 0n))), Three.same_position(G.clocked(P.expand(P.position(q)), 0n), D.position(s, a, 0n)), finished(cache, rest)) : D.Edges}:
  +p = position(s, a)
  +on = D.candidates(s, a) && inside(p)
  +t = finished(cache, rest)
  +v = finished(cache, indexed(s, q, k, a, rest))
  %decoded(s, a) : {v == D.quiet(P.expand(P.position(q)), k, D.gate(D.candidates(s, a), u => D.inside(_)), Three.same_position(G.clocked(P.expand(P.position(q)), 0n), _), t) : D.Edges}
  %allowed(D.candidates(s, a), p) : {v == D.quiet(P.expand(P.position(q)), k, _, Three.same_position(G.clocked(P.expand(P.position(q)), 0n), P.expand(p)), t) : D.Edges}
  %X.equal_exact(P.position(q), p) : {v == D.quiet(P.expand(P.position(q)), k, on, _, t) : D.Edges}
  +b = target(s, a)
  %Check.usable_exact(~W.single, D.candidates(s, a), b) :
    {v == D.quiet(P.expand(P.position(q)), k, _, X.equal(P.position(q), p), t) : D.Edges}
  %Check.equal_exact(q, b) :
    {v == D.quiet(P.expand(P.position(q)), k, Check.usable(~W.single, D.candidates(s, a), b), _, t) : D.Edges}
  J.quiet_exact(~Lower.Cache, ~Lower.sparse, cache, q, k, Check.usable(~W.single, D.candidates(s, a), b), Check.equal(q, b), rest)

def indexed_exact(+s: D.Layout, +q: P.Child, +k: A.Key, +a: A.Key, +cache: Lower.Cache, +rest: J.Pending,
    ok: {PreviousMover.child(q) == True{} : Bool}) ->
    {finished(cache, indexed(s, q, k, a, rest)) == D.quiet(P.expand(P.position(q)), k, D.enabled(s, a), Three.same_position(G.clocked(P.expand(P.position(q)), 0n), D.position(s, a, 0n)), finished(cache, rest)) : D.Edges}:
  +v = P.expand(P.position(q))
  +p = D.position(s, a, 0n)
  +t = finished(cache, rest)
  +same = Three.same_position(G.clocked(v, 0n), p)
  +on = D.candidates(s, a)
  Equal.trans(D.Edges, finished(cache, indexed(s, q, k, a, rest)), D.quiet(v, k, D.gate(on, u => D.inside(p)), same, t),
    D.quiet(v, k, D.enabled(s, a), same, t), indexed_base(s, q, k, a, cache, rest), J.permitted(q, k, p, on, D.inside(p), same, t, ok, {==}))

def weight(p: P.Position) -> Nat:
  match p:
    case P.Pos{b, _, _, _, _}: I.weight(b)

def weight_exact(+p: P.Position) -> {weight(p) == W.pieces(G.clocked(P.expand(p), 0n)) : Nat}:
  match p:
    case P.Pos{+b, _, _, _, _}: I.weight_exact(b)

def capture(small: Bool, p: P.Position, rest: J.Pending) -> J.Pending:
  match small:
    case True{}: D.Fixed{p, rest}
    case False{}: D.Other{p, True{}, rest}

def captured(+small: Bool, +cache: Lower.Cache, +p: P.Position, +rest: J.Pending) ->
    {finished(cache, capture(small, p, rest)) == D.capture(cache, P.expand(p), small, finished(cache, rest)) : D.Edges}:
  match small:
    case True{}:
      %Lower.sparse_exact(cache, p) : {finished(cache, capture(small, p, rest)) == D.Fixed{_, finished(cache, rest)} : D.Edges}
      {==}
    case False{}: {==}

def edge(+s: D.Layout, row: P.Row, rest: J.Pending) -> J.Pending:
  match row:
    case P.Played{_, +child, False{}}:
      +k = child_key(s, child)
      indexed(s, child, k, D.slot_address(s, k), rest)
    case P.Played{_, +child, True{}}:
      +q = P.position(child)
      capture(W.single(weight(q)), q, rest)

def step(s: D.Layout, row: P.Row, rest: J.Pending) -> J.Pending:
  edge(s, row, rest)

def pending(s: D.Layout, xs: P.Rows) -> J.Pending:
  P.fold(~D.Layout, ~J.Pending, ~step, s, xs, D.End{})

def nonempty(+small: Bool, +p: P.Position, +rest: J.Pending) -> {J.empty(capture(small, p, rest)) == False{} : Bool}:
  match small:
    case True{}: {==}
    case False{}: {==}

def empty_exact(+s: D.Layout, +xs: P.Rows) -> {J.empty(pending(s, xs)) == P.no_moves(xs) : Bool}:
  match xs:
    case Nil{}: {==}
    case P.Played{_, +child, True{}} <> +rest:
      +q = P.position(child)
      nonempty(W.single(weight(q)), q, pending(s, rest))
    case P.Played{_, +child, False{}} <> +rest:
      +k = child_key(s, child)
      +a = D.slot_address(s, k)
      +p = target(s, a)
      J.played(child, k, Check.usable(~W.single, D.candidates(s, a), p), Check.equal(child, p), pending(s, rest))

def edges(+s: D.Layout, cache: Lower.Cache, xs: P.Rows) -> D.Edges: finished(cache, pending(s, xs))

def exact(+s: D.Layout, +cache: Lower.Cache, +xs: P.Rows, safe: PreviousMover.All(xs)) -> {edges(s, cache, xs) == D.edges(s, cache, P.dense(xs)) : D.Edges}:
  match xs:
    case Nil{}: {==}
    case P.Played{_, +child, True{}} <> +rest:
      (_, good) = safe
      +q = P.position(child)
      +p = P.expand(q)
      %weight_exact(q) : {edges(s, cache, xs) == D.capture(cache, p, W.single(_), D.edges(s, cache, P.dense(rest))) : D.Edges}
      %exact(s, cache, rest, good) : {edges(s, cache, xs) == D.capture(cache, p, W.single(weight(q)), _) : D.Edges}
      captured(W.single(weight(q)), cache, q, pending(s, rest))
    case P.Played{_, +child, False{}} <> +rest:
      (ok, good) = safe
      +q = P.position(child)
      +p = P.expand(q)
      +k = child_key(s, child)
      +a = D.address(s, k)
      +t = edges(s, cache, rest)
      %child_exact(s, child) : {edges(s, cache, xs) == D.quiet(p, _, D.enabled(s, D.address(s, _)), Three.same_position(G.clocked(p, 0n), D.position(s, D.address(s, _), 0n)), D.edges(s, cache, P.dense(rest))) : D.Edges}
      %exact(s, cache, rest, good) : {edges(s, cache, xs) == D.quiet(p, k, D.enabled(s, a), Three.same_position(G.clocked(p, 0n), D.position(s, a, 0n)), _) : D.Edges}
      %D.addressed(s, k) : {edges(s, cache, xs) == D.quiet(p, k, D.enabled(s, _), Three.same_position(G.clocked(p, 0n), D.position(s, _, 0n)), t) : D.Edges}
      indexed_exact(s, child, k, D.slot_address(s, k), cache, pending(s, rest), ok)
