import Base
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

def position(s: D.Layout, k: A.Key) -> P.Position:
  match s:
    case D.Layout{+pair, +owner, width}: I.position(pair, owner, Index.physical(width, pair, owner, A.low(k)))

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

def inside(p: P.Position) -> Bool:
  match p:
    case P.Pos{+b, _, +r, _, _}: I.castle(U32.is_eq(r, 0), r, b) && Bool.not(W.single(I.weight(b)))

def inside_exact(+p: P.Position) -> {inside(p) == D.inside(P.expand(p)) : Bool}:
  match p:
    case P.Pos{+b, _, +r, _, _}:
      %I.weight_exact(b) : {inside(p) == Castle.on_board(r, B.expand(b)) && Bool.not(W.single(_)) : Bool}
      %I.castle_exact(U32.is_eq(r, 0), r, b, {==}) : {inside(p) == _ && Bool.not(W.single(I.weight(b))) : Bool}
      {==}

def usable(on: Bool, p: Unit -> P.Position) -> Bool:
  match on:
    case False{}: False{}
    case True{}: inside(p(Unit{}))

def usable_exact(+on: Bool, q: @u:Unit -> P.Position) ->
    {usable(on, q) == D.gate(on, u => D.inside(P.expand(q(Unit{})))) : Bool}:
  match on:
    case False{}: {==}
    case True{}: inside_exact(q(Unit{}))

def enabled(+s: D.Layout, +k: A.Key) -> Bool:
  usable(D.candidates(s, k), u => position(s, k))

def enabled_exact(+s: D.Layout, +k: A.Key) -> {enabled(s, k) == D.enabled(s, k) : Bool}:
  %decoded(s, k) : {enabled(s, k) == D.gate(D.candidates(s, k), u => D.inside(_)) : Bool}
  usable_exact(D.candidates(s, k), u => position(s, k))

def equal(p: P.Position, q: P.Position) -> Bool:
  match p q:
    case P.Pos{a, +w, r, e, _} P.Pos{b, +v, s, d, j}:
      (I.same_board(a, b) && Three.yes({w == v : Bool}, Three.same_bool(w, v))) &&
        (U32.is_eq(r, s) && (U32.is_eq(e, d) && Nat.is_eq(0n, j)))

def equal_exact(+p: P.Position, +q: P.Position) -> {equal(p, q) == Three.same_position(G.clocked(P.expand(p), 0n), P.expand(q)) : Bool}:
  match p q:
    case P.Pos{+a, +w, +r, +e, _} P.Pos{+b, +v, +s, +d, +j}:
      Equal.cong(Bool, Bool, z => (z && Three.yes({w == v : Bool}, Three.same_bool(w, v))) && (U32.is_eq(r, s) && (U32.is_eq(e, d) && Nat.is_eq(0n, j))),
        I.same_board(a, b), Three.boards_equal(B.expand(a), B.expand(b)), I.same_exact(a, b))

def quiet(q: P.Position, k: A.Key, on: Bool, same: Bool, rest: D.Edges) -> D.Edges:
  match on same:
    case True{} True{}: D.prepend(k, rest)
    case _ _: D.Other{P.expand(q), False{}, rest}

def quiet_exact(+q: P.Position, +k: A.Key, +on: Bool, +same: Bool, +rest: D.Edges) ->
    {quiet(q, k, on, same, rest) == D.quiet(P.expand(q), k, on, same, rest) : D.Edges}:
  match on same:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} _: {==}

def indexed(+s: D.Layout, +q: P.Position, +k: A.Key, +a: A.Key, rest: D.Edges) -> D.Edges:
  +p = position(s, a)
  quiet(q, k, usable(D.candidates(s, a), u => p), equal(q, p), rest)

def indexed_exact(+s: D.Layout, +q: P.Position, +k: A.Key, +a: A.Key, +rest: D.Edges) ->
    {indexed(s, q, k, a, rest) == D.quiet(P.expand(q), k, D.usable(s, a, D.position(s, a, 0n)), Three.same_position(G.clocked(P.expand(q), 0n), D.position(s, a, 0n)), rest) : D.Edges}:
  +p = position(s, a)
  +on = usable(D.candidates(s, a), u => p)
  %decoded(s, a) : {indexed(s, q, k, a, rest) == D.quiet(P.expand(q), k, D.usable(s, a, _), Three.same_position(G.clocked(P.expand(q), 0n), _), rest) : D.Edges}
  %usable_exact(D.candidates(s, a), u => p) : {indexed(s, q, k, a, rest) == D.quiet(P.expand(q), k, _, Three.same_position(G.clocked(P.expand(q), 0n), P.expand(p)), rest) : D.Edges}
  %equal_exact(q, p) : {indexed(s, q, k, a, rest) == D.quiet(P.expand(q), k, on, _, rest) : D.Edges}
  quiet_exact(q, k, on, equal(q, p), rest)

def edge(+s: D.Layout, cache: Lower.Cache, row: P.Row, rest: D.Edges) -> D.Edges:
  match row:
    case P.Played{_, +q, False{}}:
      +k = key(s, q)
      indexed(s, q, k, D.address(s, k), rest)
    case P.Played{_, q, True{}}:
      +p = P.expand(q)
      D.capture(cache, p, W.single(W.pieces(G.clocked(p, 0n))), rest)

def edges(+s: D.Layout, +cache: Lower.Cache, xs: P.Rows) -> D.Edges:
  match xs:
    case Nil{}: D.End{}
    case row <> rest: edge(s, cache, row, edges(s, cache, rest))

def exact(+s: D.Layout, +cache: Lower.Cache, +xs: P.Rows) -> {edges(s, cache, xs) == D.edges(s, cache, P.dense(xs)) : D.Edges}:
  match xs:
    case Nil{}: {==}
    case P.Played{_, +q, True{}} <> +rest:
      +p = P.expand(q)
      Equal.cong(D.Edges, D.Edges, t => D.capture(cache, p, W.single(W.pieces(G.clocked(p, 0n))), t), edges(s, cache, rest), D.edges(s, cache, P.dense(rest)), exact(s, cache, rest))
    case P.Played{_, +q, False{}} <> +rest:
      +p = P.expand(q)
      +k = key(s, q)
      +a = D.address(s, k)
      +t = edges(s, cache, rest)
      %key_exact(s, q) : {edges(s, cache, xs) == D.quiet(p, _, D.enabled(s, D.address(s, _)), Three.same_position(G.clocked(p, 0n), D.position(s, D.address(s, _), 0n)), D.edges(s, cache, P.dense(rest))) : D.Edges}
      %exact(s, cache, rest) : {edges(s, cache, xs) == D.quiet(p, k, D.enabled(s, a), Three.same_position(G.clocked(p, 0n), D.position(s, a, 0n)), _) : D.Edges}
      indexed_exact(s, q, k, a, t)
