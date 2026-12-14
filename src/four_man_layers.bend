import Base
import ./table_address.bend as Addr
import ../laws/laws.bend as L
import ../laws/move_rules.bend as C
import ./four_man_graph.bend as D
import ./castling.bend as Castle
import ./four_man_material.bend as M
import ./four_man_value.bend as F
import ./material_weight.bend as W
import ./wdl_trie.bend as T
import ./capture_tables.bend as Lower
import ./three_man_graph.bend as G
import ./three_man_value.bend as V
import ./three_man_layers.bend as Three
import ./move_exact.bend as E
import ./king_safety.bend as K
import ./three_man_moves_fast.bend as Fast
import ./sparse_moves.bend as S
import ./four_man_sparse_edges.bend as Edges

type Graph is Data:
  Outside{}
  Vertex{live: Bool, mate: Bool, edges: D.Edges}
  Partition{left: Graph, right: Graph}

def partition(l: Graph, r: Graph) -> Graph:
  match l r:
    case Outside{} Outside{}: Outside{}
    case _ _: Partition{l, r}

def describe(+layout: D.Layout, cache: Lower.Cache, +p: C.Position, +xs: E.Rows) -> Graph:
  +empty = L.no_moves(xs)
  Vertex{Bool.not(empty), Fast.mate(empty, p), D.edges(layout, cache, xs)}

def no_moves(xs: S.Rows) -> Bool:
  match xs:
    case Nil{}: True{}
    case _ <> _: False{}

def empty_exact(+xs: S.Rows) -> {no_moves(xs) == L.no_moves(S.dense(xs)) : Bool}:
  match xs:
    case Nil{}: {==}
    case _ <> _: {==}

def mate(empty: Bool, p: S.Position) -> Bool:
  match empty:
    case False{}: False{}
    case True{}: Fast.in_check(S.expand(p))

def mate_exact(+empty: Bool, +p: S.Position) -> {mate(empty, p) == Fast.mate(empty, S.expand(p)) : Bool}:
  match empty:
    case True{}: {==}
    case False{}: {==}

def compact(+layout: D.Layout, cache: Lower.Cache, p: S.Position, +xs: S.Rows) -> Graph:
  +empty = no_moves(xs)
  Vertex{Bool.not(empty), mate(empty, p), Edges.edges(layout, cache, xs)}

def compact_exact(+s: D.Layout, +cache: Lower.Cache, +p: S.Position, +xs: S.Rows) ->
    {compact(s, cache, p, xs) == describe(s, cache, S.expand(p), S.dense(xs)) : Graph}:
  +empty = no_moves(xs)
  %empty_exact(xs) : {compact(s, cache, p, xs) == Vertex{Bool.not(_), Fast.mate(_, S.expand(p)), D.edges(s, cache, S.dense(xs))} : Graph}
  %mate_exact(empty, p) : {compact(s, cache, p, xs) == Vertex{Bool.not(empty), _, D.edges(s, cache, S.dense(xs))} : Graph}
  %Edges.exact(s, cache, xs) : {compact(s, cache, p, xs) == Vertex{Bool.not(empty), mate(empty, p), _} : Graph}
  {==}

def vertex(+layout: D.Layout, cache: Lower.Cache, +k: Addr.Key, on: Bool) -> Graph:
  match on:
    case False{}: Outside{}
    case True{}:
      +p = Edges.position(layout, k)
      compact(layout, cache, p, S.moves(p))

def described(+s: D.Layout, +cache: Lower.Cache, +k: Addr.Key) ->
    {vertex(s, cache, k, True{}) == describe(s, cache, D.position(s, k, 0n), Fast.all_moves(D.position(s, k, 0n))) : Graph}:
  +p = Edges.position(s, k)
  %Edges.decoded(s, k) : {vertex(s, cache, k, True{}) == describe(s, cache, _, Fast.all_moves(_)) : Graph}
  %S.exact(p) : {vertex(s, cache, k, True{}) == describe(s, cache, S.expand(p), _) : Graph}
  compact_exact(s, cache, p, S.moves(p))

def graph(n: Nat, +bit: Addr.Key, +prefix: Addr.Key, +layout: D.Layout, +cache: Lower.Cache) -> Graph:
  match n:
    case 0n: vertex(layout, cache, prefix, Edges.enabled(layout, prefix))
    case 1n++d:
      +next = Addr.double(bit)
      a b = graph(d, next, prefix, layout, cache) graph(d, next, Addr.combine(prefix, bit), layout, cache)
      partition(a, b)

def node(f: Nat, +h: Nat, prev: T.Table, on: Bool, mate: Bool, edges: D.Edges) -> L.WDL:
  match f:
    case 0n: V.terminal_value(Nat.is_lt(h, 100n), mate)
    case 1n++n: Three.select_score(on, Nat.is_lt(h, 100n), mate, u => D.evaluate(n, h, prev, edges, L.Loss{}))

def sweep(+f: Nat, +h: Nat, +prev: T.Table, g: Graph) -> T.Table:
  match g:
    case Outside{}: T.Uniform{L.Draw{}}
    case Vertex{on, mate, edges}: T.Uniform{node(f, h, prev, on, mate, edges)}
    case Partition{l, r}:
      a b = sweep(f, h, prev, l) sweep(f, h, prev, r)
      T.join(a, b)

def partition_sweep(+f: Nat, +h: Nat, +prev: T.Table, +l: Graph, +r: Graph) ->
    {sweep(f, h, prev, partition(l, r)) == T.join(sweep(f, h, prev, l), sweep(f, h, prev, r)) : T.Table}:
  match l r:
    case Outside{} Outside{}: {==}
    case Outside{} Vertex{_, _, _}: {==}
    case Outside{} Partition{_, _}: {==}
    case Vertex{_, _, _} _: {==}
    case Partition{_, _} _: {==}

def layers(+plies: Nat, +h: Nat, +g: Graph) -> T.Table:
  match plies:
    case 0n: sweep(0n, h, T.Uniform{L.Draw{}}, g)
    case 1n++f: sweep(1n+f, h, layers(f, 1n+h, g), g)

def generate(+width: Nat, +layout: D.Layout, cache: Lower.Cache, plies: Nat, h: Nat) -> T.Table:
  layers(plies, h, graph(width, Addr.one(), Addr.zero(), layout, cache))

def Previous(f: Nat, +layout: D.Layout, +h: Nat, prev: T.Table) -> Data:
  match f:
    case 0n: Unit
    case 1n+n: D.Valid(layout, n, 1n+h, prev)

def not_true(+x: Bool, ok: {Bool.not(x) == True{} : Bool}) -> {x == False{} : Bool}:
  match x:
    case False{}: {==}
    case True{}: Equal.sym(Bool, False{}, True{}, ok)

def large(+layout: D.Layout, +k: Addr.Key, yes: {D.enabled(layout, k) == True{} : Bool}) ->
    {W.single(W.pieces(D.position(layout, k, 0n))) == False{} : Bool}:
  +p = D.position(layout, k, 0n)
  +ok = D.accepted(D.candidates(layout, k), u => D.inside(p), yes)
  +s = W.single(W.pieces(p))
  not_true(s, K.and_right(Castle.consistent(p), Bool.not(s), ok))

def clock_material(+p: C.Position, +h: Nat) -> {W.pieces(G.clocked(p, h)) == W.pieces(p) : Nat}:
  match p:
    case C.Pos{_, _, _, _, _}: {==}

def large_layer(+p: C.Position, +f: Nat, no: {W.single(W.pieces(p)) == False{} : Bool}) ->
    {F.layer(1n+f, p) == F.play(p, u => F.fold(f, V.moves(p), L.Loss{})) : L.WDL}:
  %Equal.sym(Bool, W.single(W.pieces(p)), False{}, no) :
    {F.select(_, p, u => F.play(p, t => F.fold(f, V.moves(p), L.Loss{}))) == F.play(p, u => F.fold(f, V.moves(p), L.Loss{})) : L.WDL}
  {==}

def large_zero(+p: C.Position, no: {W.single(W.pieces(p)) == False{} : Bool}) -> {F.layer(0n, p) == V.terminal(p) : L.WDL}:
  %Equal.sym(Bool, W.single(W.pieces(p)), False{}, no) : {F.select(_, p, u => V.terminal(p)) == V.terminal(p) : L.WDL}
  {==}

def node_correct(+f: Nat, +h: Nat, +layout: D.Layout, +cache: Lower.Cache, +p: C.Position, +xs: E.Rows, +prev: T.Table,
    +no: {W.single(W.pieces(G.clocked(p, h))) == False{} : Bool},
    +moves: {G.rows(h, xs) == V.moves(G.clocked(p, h)) : E.Rows}, valid: Previous(f, layout, h, prev), good: Lower.Good(cache)) ->
    {node(f, h, prev, Bool.not(L.no_moves(xs)), L.in_check(p) && L.no_moves(xs), D.edges(layout, cache, xs)) == F.layer(f, G.clocked(p, h)) : L.WDL}:
  match f:
    case 0n:
      +q = G.clocked(p, h)
      empty = Equal.trans(Bool, L.no_moves(xs), L.no_moves(G.rows(h, xs)), L.no_moves(V.moves(q)),
        Equal.sym(Bool, L.no_moves(G.rows(h, xs)), L.no_moves(xs), G.empty_rows(h, xs)), Equal.cong(E.Rows, Bool, L.no_moves, G.rows(h, xs), V.moves(q), moves))
      %Equal.sym(L.WDL, F.layer(0n, q), V.terminal(q), large_zero(q, no)) :
        {V.terminal_value(Nat.is_lt(h, 100n), L.in_check(p) && L.no_moves(xs)) == _ : L.WDL}
      Three.terminal_clock(p, h, L.no_moves(xs), empty)
    case 1n++n:
      +q = G.clocked(p, h)
      +empty = L.no_moves(xs)
      +on = Bool.not(empty)
      +mate = L.in_check(p) && empty
      +result = D.evaluate(n, h, prev, D.edges(layout, cache, xs), L.Loss{})
      +eq = Equal.trans(Bool, empty, L.no_moves(G.rows(h, xs)), L.no_moves(V.moves(q)),
        Equal.sym(Bool, L.no_moves(G.rows(h, xs)), empty, G.empty_rows(h, xs)), Equal.cong(E.Rows, Bool, L.no_moves, G.rows(h, xs), V.moves(q), moves))
      steps = Equal.trans(L.WDL, result, F.fold(n, G.rows(h, xs), L.Loss{}), F.fold(n, V.moves(q), L.Loss{}),
        D.correct(layout, cache, xs, L.Loss{}, n, h, prev, valid, good), Equal.cong(E.Rows, L.WDL, r => F.fold(n, r, L.Loss{}), G.rows(h, xs), V.moves(q), moves))
      %Equal.sym(L.WDL, F.layer(1n+n, q), F.play(q, u => F.fold(n, V.moves(q), L.Loss{})), large_layer(q, n, no)) :
        {Three.select_score(on, Nat.is_lt(h, 100n), mate, u => result) == _ : L.WDL}
      %eq : {Three.select_score(on, Nat.is_lt(h, 100n), mate, u => result) == V.select(Bool.not(_), q, u => F.fold(n, V.moves(q), L.Loss{})) : L.WDL}
      Three.select_correct(on, Nat.is_lt(h, 100n), mate, q, result, F.fold(n, V.moves(q), L.Loss{}), Three.terminal_clock(p, h, empty, eq), steps)

def vertex_correct(+on: Bool, +layout: D.Layout, +cache: Lower.Cache, +k: Addr.Key, +f: Nat, +h: Nat, +prev: T.Table,
                   +yes: {D.enabled(layout, k) == on : Bool}, valid: Previous(f, layout, h, prev), good: Lower.Good(cache)) ->
    {sweep(f, h, prev, vertex(layout, cache, k, on)) == T.Uniform{D.slot(layout, f, h, k)} : T.Table}:
  match on:
    case False{}:
      %Equal.sym(Bool, D.enabled(layout, k), False{}, yes) :
        {T.Uniform{L.Draw{}} == T.Uniform{D.stored(_, u => F.layer(f, D.position(layout, k, h)))} : T.Table}
      {==}
    case True{}:
      +p = D.position(layout, k, 0n)
      +xs = V.moves(p)
      +q = G.clocked(p, h)
      big = Equal.trans(Bool, W.single(W.pieces(q)), W.single(W.pieces(p)), False{},
        Equal.cong(Nat, Bool, W.single, W.pieces(q), W.pieces(p), clock_material(p, h)), large(layout, k, yes))
      %Equal.sym(Graph, vertex(layout, cache, k, True{}), describe(layout, cache, p, Fast.all_moves(p)), described(layout, cache, k)) :
        {sweep(f, h, prev, _) == T.Uniform{D.slot(layout, f, h, k)} : T.Table}
      %Equal.sym(E.Rows, Fast.all_moves(p), xs, Fast.all_exact(p)) :
        {sweep(f, h, prev, describe(layout, cache, p, _)) == T.Uniform{D.slot(layout, f, h, k)} : T.Table}
      %Equal.sym(L.WDL, D.slot(layout, f, h, k), F.layer(f, D.position(layout, k, h)), D.active_slot(layout, k, f, h, yes)) :
        {sweep(f, h, prev, describe(layout, cache, p, xs)) == T.Uniform{_} : T.Table}
      %D.reclock(layout, k, h) : {sweep(f, h, prev, describe(layout, cache, p, xs)) == T.Uniform{F.layer(f, _)} : T.Table}
      +empty = L.no_moves(xs)
      %Equal.sym(Bool, Fast.mate(empty, p), L.in_check(p) && empty, Fast.mate_exact(empty, p)) :
        {T.Uniform{node(f, h, prev, Bool.not(empty), _, D.edges(layout, cache, xs))} == T.Uniform{F.layer(f, q)} : T.Table}
      Equal.cong(L.WDL, T.Table, v => T.Uniform{v}, node(f, h, prev, Bool.not(L.no_moves(xs)), L.in_check(p) && L.no_moves(xs), D.edges(layout, cache, xs)),
        F.layer(f, q), node_correct(f, h, layout, cache, p, xs, prev, big, G.fast_moves(p, h, 64n), valid, good))

def swept(+n: Nat, +bit: Addr.Key, +prefix: Addr.Key, +layout: D.Layout, +cache: Lower.Cache, +f: Nat, +h: Nat, +prev: T.Table,
          +valid: Previous(f, layout, h, prev), +good: Lower.Good(cache)) ->
    T.Good(D.slot(layout, f, h), n, bit, prefix, sweep(f, h, prev, graph(n, bit, prefix, layout, cache))):
  match n:
    case 0n: vertex_correct(Edges.enabled(layout, prefix), layout, cache, prefix, f, h, prev, Equal.sym(Bool, Edges.enabled(layout, prefix), D.enabled(layout, prefix), Edges.enabled_exact(layout, prefix)), valid, good)
    case 1n++d:
      +next = Addr.double(bit)
      +right = Addr.combine(prefix, bit)
      +l = graph(d, next, prefix, layout, cache)
      +r = graph(d, next, right, layout, cache)
      %Equal.sym(T.Table, sweep(f, h, prev, partition(l, r)), T.join(sweep(f, h, prev, l), sweep(f, h, prev, r)), partition_sweep(f, h, prev, l, r)) :
        T.Good(D.slot(layout, f, h), 1n+d, bit, prefix, _)
      T.children(D.slot(layout, f, h), d, bit, prefix,
        sweep(f, h, prev, graph(d, next, prefix, layout, cache)), sweep(f, h, prev, graph(d, next, right, layout, cache)),
        swept(d, next, prefix, layout, cache, f, h, prev, valid, good), swept(d, next, right, layout, cache, f, h, prev, valid, good))

def iterated(+plies: Nat, +h: Nat, +width: Nat, +pair: M.Pairing, +owner: Bool, +cache: Lower.Cache, +good: Lower.Good(cache)) ->
    D.Valid(D.Layout{pair, owner, width}, plies, h, generate(width, D.Layout{pair, owner, width}, cache, plies, h)):
  match plies:
    case 0n: swept(width, Addr.one(), Addr.zero(), D.Layout{pair, owner, width}, cache, 0n, h, T.Uniform{L.Draw{}}, Unit{}, good)
    case 1n++f:
      +layout = {D.Layout{pair, owner, width} : D.Layout}
      swept(width, Addr.one(), Addr.zero(), layout, cache, 1n+f, h, generate(width, layout, cache, f, 1n+h), iterated(f, 1n+h, width, pair, owner, cache, good), good)
