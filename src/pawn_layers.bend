import Base
import ./three_man_moves_fast.bend as Fast
import ./table_address.bend as Addr
import ../laws/laws.bend as L
import ../laws/move_rules.bend as C
import ./table_layout.bend as I
import ./pawn_graph.bend as D
import ./pawn_cache.bend as B
import ./pawn_value.bend as PV
import ./pawn_progress.bend as R
import ./pawn_moves.bend as P
import ./pawn_index.bend as PI
import ./pawn_sparse.bend as Sparse
import ./sparse_moves.bend as S
import ./wdl_trie.bend as T
import ./four_man_graph.bend as Four
import ./four_man_layers.bend as Graph
import ./three_man_layers.bend as Three
import ./three_man_graph.bend as G
import ./three_man_value.bend as V
import ./king_safety.bend as K
import ./material_weight.bend as W
import ./move_exact.bend as E

def describe(+w: Nat, +s: I.Layout, cache: B.Stock, +p: C.Position, +xs: E.Rows) -> Graph.Graph:
  +empty = L.no_moves(xs)
  Graph.Vertex{Bool.not(empty), Fast.mate(empty, p), D.edges(w, s, cache, xs)}

def compact(+w: Nat, +c: Bool, +layout: PI.Layout, stock: B.Stock, p: S.Position, +xs: S.Rows) -> Graph.Graph:
  +empty = Graph.no_moves(xs)
  Graph.Vertex{Bool.not(empty), Graph.mate(empty, p), Sparse.edges(w, c, layout, stock, xs)}

def compact_exact(+w: Nat, +c: Bool, +s: PI.Layout, +stock: B.Stock, +p: S.Position, +xs: S.Rows) ->
    {compact(w, c, s, stock, p, xs) == describe(w, Sparse.layout(c, s), stock, S.expand(p), S.dense(xs)) : Graph.Graph}:
  +l = Sparse.layout(c, s)
  +empty = Graph.no_moves(xs)
  %Graph.empty_exact(xs) : {compact(w, c, s, stock, p, xs) == Graph.Vertex{Bool.not(_), Fast.mate(_, S.expand(p)), D.edges(w, l, stock, S.dense(xs))} : Graph.Graph}
  %Graph.mate_exact(empty, p) : {compact(w, c, s, stock, p, xs) == Graph.Vertex{Bool.not(empty), _, D.edges(w, l, stock, S.dense(xs))} : Graph.Graph}
  %Sparse.exact(w, c, s, stock, xs) : {compact(w, c, s, stock, p, xs) == Graph.Vertex{Bool.not(empty), Graph.mate(empty, p), _} : Graph.Graph}
  {==}

def fixed(w: Nat, +c: Bool, +s: PI.Layout, ep: U32, stock: B.Stock, k: Addr.Key) -> Graph.Graph:
  +p = Sparse.position(c, s, k, ep)
  compact(w, c, s, stock, p, S.moves(p))

def fixed_exact(+w: Nat, +c: Bool, +s: PI.Layout, +ep: U32, +stock: B.Stock, +k: Addr.Key) ->
    {fixed(w, c, s, ep, stock, k) == describe(w, Sparse.layout(c, s), stock, I.position(Sparse.layout(c, s), k, ep, 0n), Fast.all_moves(I.position(Sparse.layout(c, s), k, ep, 0n))) : Graph.Graph}:
  +p = Sparse.position(c, s, k, ep)
  +l = Sparse.layout(c, s)
  %Sparse.decoded(c, s, k, ep) : {fixed(w, c, s, ep, stock, k) == describe(w, l, stock, _, Fast.all_moves(_)) : Graph.Graph}
  %S.exact(p) : {fixed(w, c, s, ep, stock, k) == describe(w, l, stock, S.expand(p), _) : Graph.Graph}
  compact_exact(w, c, s, stock, p, S.moves(p))

def active(+w: Nat, +s: I.Layout, ep: U32, cache: B.Stock, k: Addr.Key) -> Graph.Graph:
  match s:
    case I.Layout{c, I.FixedPawns{p}}: fixed(w, c, p, ep, cache, k)
    case I.Layout{_, I.Grouped{_, _}}:
      +p = I.position(s, k, ep, 0n)
      describe(w, s, cache, p, Fast.all_moves(p))

def active_exact(+w: Nat, +s: I.Layout, +ep: U32, +cache: B.Stock, +k: Addr.Key) ->
    {active(w, s, ep, cache, k) == describe(w, s, cache, I.position(s, k, ep, 0n), Fast.all_moves(I.position(s, k, ep, 0n))) : Graph.Graph}:
  match s:
    case I.Layout{+c, I.FixedPawns{+p}}: fixed_exact(w, c, p, ep, cache, k)
    case I.Layout{_, I.Grouped{_, _}}: {==}

def enabled(+s: I.Layout, +k: Addr.Key) -> Bool:
  match s:
    case I.Layout{c, I.FixedPawns{p}}: Sparse.enabled(c, p, k)
    case I.Layout{_, I.Grouped{_, _}}: I.enabled(s, k)

def enabled_exact(+s: I.Layout, +k: Addr.Key) -> {enabled(s, k) == I.enabled(s, k) : Bool}:
  match s:
    case I.Layout{+c, I.FixedPawns{+p}}: Sparse.enabled_exact(c, p, k)
    case I.Layout{_, I.Grouped{_, _}}: {==}

def vertex(w: Nat, s: I.Layout, ep: U32, cache: B.Stock, k: Addr.Key, on: Bool) -> Graph.Graph:
  match on:
    case False{}: Graph.Outside{}
    case True{}: active(w, s, ep, cache, k)

def graph(n: Nat, +bit: Addr.Key, +prefix: Addr.Key, +w: Nat, +s: I.Layout, +ep: U32, +cache: B.Stock) -> Graph.Graph:
  match n:
    case 0n: vertex(w, s, ep, cache, prefix, enabled(s, prefix))
    case 1n++d:
      +next = Addr.double(bit)
      left right = graph(d, next, prefix, w, s, ep, cache) graph(d, next, Addr.combine(prefix, bit), w, s, ep, cache)
      Graph.partition(left, right)

def node(+h: Nat, +prev: T.Table, live: Bool, mate: Bool, edges: Four.Edges) -> L.WDL:
  Three.select_score(live, Nat.is_lt(h, 100n), mate, u => D.evaluate(h, prev, edges, L.Loss{}))

def sweep(+h: Nat, +prev: T.Table, g: Graph.Graph) -> T.Table:
  match g:
    case Graph.Outside{}: T.Uniform{L.Draw{}}
    case Graph.Vertex{on, mate, edges}: T.Uniform{node(h, prev, on, mate, edges)}
    case Graph.Partition{left, right}:
      a b = sweep(h, prev, left) sweep(h, prev, right)
      T.join(a, b)

def partition_sweep(+h: Nat, +prev: T.Table, +l: Graph.Graph, +r: Graph.Graph) ->
    {sweep(h, prev, Graph.partition(l, r)) == T.join(sweep(h, prev, l), sweep(h, prev, r)) : T.Table}:
  match l r:
    case Graph.Outside{} Graph.Outside{}: {==}
    case Graph.Outside{} Graph.Vertex{_, _, _}: {==}
    case Graph.Outside{} Graph.Partition{_, _}: {==}
    case Graph.Vertex{_, _, _} _: {==}
    case Graph.Partition{_, _} _: {==}

def layers(n: Nat, +h: Nat, +g: Graph.Graph) -> T.Table:
  match n:
    case 0n: T.Uniform{L.Draw{}}
    case 1n+f: sweep(h, layers(f, 1n+h, g), g)

def large(+s: I.Layout, +k: Addr.Key, +ep: U32, +h: Nat, yes: {I.enabled(s, k) == True{} : Bool}) ->
    {PV.legacy(W.pieces(I.position(s, k, ep, h))) == False{} : Bool}:
  +small = PV.legacy(W.pieces(I.position(s, k, 64, 0n)))
  +ok = Four.accepted(I.candidate(s, k), u => I.allowed(s, k, I.position(s, k, 64, 0n)), yes)
  Graph.not_true(small, K.and_right(I.valid_board(s, k, I.position(s, k, 64, 0n)), Bool.not(small), ok))

def expanded(+p: C.Position, +big: {PV.legacy(W.pieces(p)) == False{} : Bool}, +under: {Nat.is_lt(C.clock(p), 100n) == True{} : Bool}) ->
    {PV.value(p) == V.select(Bool.not(L.no_moves(V.moves(p))), p, u => D.best(V.moves(p), L.Loss{})) : L.WDL}:
  +h = C.clock(p)
  +r = R.rank(p)
  +f = {1n+PV.twice(PV.plies(r, h)) : Nat}
  %Equal.sym(Bool, PV.legacy(W.pieces(p)), False{}, big) : {PV.decide(_, Nat.is_lt(h, 100n), p, u => PV.run(f, V.moves(p), L.Loss{}, PV.Fold{})) == V.select(Bool.not(L.no_moves(V.moves(p))), p, u => D.best(V.moves(p), L.Loss{})) : L.WDL}
  %Equal.sym(Bool, Nat.is_lt(h, 100n), True{}, under) : {PV.decide(False{}, _, p, u => PV.run(f, V.moves(p), L.Loss{}, PV.Fold{})) == V.select(Bool.not(L.no_moves(V.moves(p))), p, u => D.best(V.moves(p), L.Loss{})) : L.WDL}
  Equal.cong(L.WDL, L.WDL, v => V.select(Bool.not(L.no_moves(V.moves(p))), p, u => v),
    PV.run(f, V.moves(p), L.Loss{}, PV.Fold{}), D.best(V.moves(p), L.Loss{}), PV.folded(h, r, V.moves(p), L.Loss{}, P.legal(p), under))

def node_correct(+w: Nat, +s: I.Layout, +cache: B.Stock, +p: C.Position, +xs: E.Rows, +h: Nat, +prev: T.Table,
    big: {PV.legacy(W.pieces(G.clocked(p, h))) == False{} : Bool}, +under: {Nat.is_lt(h, 100n) == True{} : Bool},
    +moves: {G.rows(h, xs) == V.moves(G.clocked(p, h)) : E.Rows}, valid: B.Valid(w, s, 64, 1n+h, prev), good: B.Sound(cache)) ->
    {node(h, prev, Bool.not(L.no_moves(xs)), L.in_check(p) && L.no_moves(xs), D.edges(w, s, cache, xs)) == PV.value(G.clocked(p, h)) : L.WDL}:
  +q = G.clocked(p, h)
  +empty = L.no_moves(xs)
  +on = Bool.not(empty)
  +mate = L.in_check(p) && empty
  +v = D.evaluate(h, prev, D.edges(w, s, cache, xs), L.Loss{})
  +eq = Equal.trans(Bool, empty, L.no_moves(G.rows(h, xs)), L.no_moves(V.moves(q)), Equal.sym(Bool, L.no_moves(G.rows(h, xs)), empty, G.empty_rows(h, xs)),
    Equal.cong(E.Rows, Bool, L.no_moves, G.rows(h, xs), V.moves(q), moves))
  steps = Equal.trans(L.WDL, v, D.best(G.rows(h, xs), L.Loss{}), D.best(V.moves(q), L.Loss{}), D.correct(w, s, cache, xs, L.Loss{}, h, prev, valid, good),
    Equal.cong(E.Rows, L.WDL, rs => D.best(rs, L.Loss{}), G.rows(h, xs), V.moves(q), moves))
  below = Equal.trans(Bool, Nat.is_lt(C.clock(q), 100n), Nat.is_lt(h, 100n), True{},
    Equal.cong(Nat, Bool, j => Nat.is_lt(j, 100n), C.clock(q), h, G.time(p, h)), under)
  %Equal.sym(L.WDL, PV.value(q), V.select(Bool.not(L.no_moves(V.moves(q))), q, u => D.best(V.moves(q), L.Loss{})), expanded(q, big, below)) :
    {Three.select_score(on, Nat.is_lt(h, 100n), mate, u => v) == _ : L.WDL}
  %eq : {Three.select_score(on, Nat.is_lt(h, 100n), mate, u => v) == V.select(Bool.not(_), q, u => D.best(V.moves(q), L.Loss{})) : L.WDL}
  Three.select_correct(on, Nat.is_lt(h, 100n), mate, q, v, D.best(V.moves(q), L.Loss{}), Three.terminal_clock(p, h, empty, eq), steps)

def vertex_correct(+on: Bool, +w: Nat, +s: I.Layout, +ep: U32, +cache: B.Stock, +k: Addr.Key, +h: Nat, +prev: T.Table,
    +yes: {I.enabled(s, k) == on : Bool}, under: {Nat.is_lt(h, 100n) == True{} : Bool}, valid: B.Valid(w, s, 64, 1n+h, prev), good: B.Sound(cache)) ->
    {sweep(h, prev, vertex(w, s, ep, cache, k, on)) == T.Uniform{B.slot(s, ep, h, k)} : T.Table}:
  match on:
    case False{}:
      %Equal.sym(Bool, I.enabled(s, k), False{}, yes) : {T.Uniform{L.Draw{}} == T.Uniform{Four.stored(_, u => PV.value(I.position(s, k, ep, h)))} : T.Table}
      {==}
    case True{}:
      +p = I.position(s, k, ep, 0n)
      +xs = V.moves(p)
      +q = G.clocked(p, h)
      %Equal.sym(Graph.Graph, active(w, s, ep, cache, k), describe(w, s, cache, p, Fast.all_moves(p)), active_exact(w, s, ep, cache, k)) :
        {sweep(h, prev, _) == T.Uniform{B.slot(s, ep, h, k)} : T.Table}
      %Equal.sym(E.Rows, Fast.all_moves(p), xs, Fast.all_exact(p)) :
        {sweep(h, prev, describe(w, s, cache, p, _)) == T.Uniform{B.slot(s, ep, h, k)} : T.Table}
      %Equal.sym(L.WDL, B.slot(s, ep, h, k), PV.value(I.position(s, k, ep, h)), B.active(s, ep, h, k, yes)) :
        {sweep(h, prev, describe(w, s, cache, p, xs)) == T.Uniform{_} : T.Table}
      +empty = L.no_moves(xs)
      %Equal.sym(Bool, Fast.mate(empty, p), L.in_check(p) && empty, Fast.mate_exact(empty, p)) :
        {T.Uniform{node(h, prev, Bool.not(empty), _, D.edges(w, s, cache, xs))} == T.Uniform{PV.value(I.position(s, k, ep, h))} : T.Table}
      Equal.cong(L.WDL, T.Table, v => T.Uniform{v}, node(h, prev, Bool.not(L.no_moves(xs)), L.in_check(p) && L.no_moves(xs), D.edges(w, s, cache, xs)),
        PV.value(q), node_correct(w, s, cache, p, xs, h, prev, large(s, k, ep, h, yes), under, G.fast_moves(p, h, 64n), valid, good))

def swept(+n: Nat, +bit: Addr.Key, +prefix: Addr.Key, +w: Nat, +s: I.Layout, +ep: U32, +cache: B.Stock, +h: Nat, +prev: T.Table,
          +under: {Nat.is_lt(h, 100n) == True{} : Bool}, +valid: B.Valid(w, s, 64, 1n+h, prev), +good: B.Sound(cache)) ->
    T.Good(B.slot(s, ep, h), n, bit, prefix, sweep(h, prev, graph(n, bit, prefix, w, s, ep, cache))):
  match n:
    case 0n: vertex_correct(enabled(s, prefix), w, s, ep, cache, prefix, h, prev, Equal.sym(Bool, enabled(s, prefix), I.enabled(s, prefix), enabled_exact(s, prefix)), under, valid, good)
    case 1n++d:
      +next = Addr.double(bit)
      +right = Addr.combine(prefix, bit)
      +l = graph(d, next, prefix, w, s, ep, cache)
      +r = graph(d, next, right, w, s, ep, cache)
      %Equal.sym(T.Table, sweep(h, prev, Graph.partition(l, r)), T.join(sweep(h, prev, l), sweep(h, prev, r)), partition_sweep(h, prev, l, r)) :
        T.Good(B.slot(s, ep, h), 1n+d, bit, prefix, _)
      T.children(B.slot(s, ep, h), d, bit, prefix, sweep(h, prev, graph(d, next, prefix, w, s, ep, cache)),
        sweep(h, prev, graph(d, next, right, w, s, ep, cache)), swept(d, next, prefix, w, s, ep, cache, h, prev, under, valid, good),
        swept(d, next, right, w, s, ep, cache, h, prev, under, valid, good))

def boundary(+s: I.Layout, +k: Addr.Key, +h: Nat, +on: Bool, yes: {I.enabled(s, k) == on : Bool}, past: {Nat.is_lt(h, 100n) == False{} : Bool}) ->
    {L.Draw{} == Four.stored(on, u => PV.value(I.position(s, k, 64, h))) : L.WDL}:
  match on:
    case False{}: {==}
    case True{}:
      +p = I.position(s, k, 64, h)
      +f = {1n+PV.twice(PV.plies(R.rank(p), h)) : Nat}
      %Equal.sym(Bool, PV.legacy(W.pieces(p)), False{}, large(s, k, 64, h, yes)) :
        {L.Draw{} == PV.decide(_, Nat.is_lt(h, 100n), p, u => PV.run(f, V.moves(p), L.Loss{}, PV.Fold{})) : L.WDL}
      %Equal.sym(Bool, Nat.is_lt(h, 100n), False{}, past) :
        {L.Draw{} == PV.decide(False{}, _, p, u => PV.run(f, V.moves(p), L.Loss{}, PV.Fold{})) : L.WDL}
      {==}

def cutoff(+n: Nat, +bit: Addr.Key, +prefix: Addr.Key, +s: I.Layout, +h: Nat, +past: {Nat.is_lt(h, 100n) == False{} : Bool}) ->
    T.Good(B.slot(s, 64, h), n, bit, prefix, T.Uniform{L.Draw{}}):
  match n:
    case 0n: Equal.cong(L.WDL, T.Table, v => T.Uniform{v}, L.Draw{}, B.slot(s, 64, h, prefix), boundary(s, prefix, h, I.enabled(s, prefix), {==}, past))
    case 1n++d: (cutoff(d, Addr.double(bit), prefix, s, h, past), cutoff(d, Addr.double(bit), Addr.combine(prefix, bit), s, h, past))

def horizon(n: Nat, +h: Nat) -> Bool:
  match n:
    case 0n: Bool.not(Nat.is_lt(h, 100n))
    case 1n+f: Nat.is_lt(h, 100n) && horizon(f, 1n+h)

def iterated(+n: Nat, +h: Nat, +w: Nat, +s: I.Layout, +cache: B.Stock, +fits: {horizon(n, h) == True{} : Bool}, +good: B.Sound(cache)) ->
    B.Valid(w, s, 64, h, layers(n, h, graph(w, Addr.one(), Addr.zero(), w, s, 64, cache))):
  match n:
    case 0n: cutoff(w, Addr.one(), Addr.zero(), s, h, Graph.not_true(Nat.is_lt(h, 100n), fits))
    case 1n++f:
      below = K.and_left(Nat.is_lt(h, 100n), horizon(f, 1n+h), fits)
      tail = K.and_right(Nat.is_lt(h, 100n), horizon(f, 1n+h), fits)
      swept(w, Addr.one(), Addr.zero(), w, s, 64, cache, h, layers(f, 1n+h, graph(w, Addr.one(), Addr.zero(), w, s, 64, cache)), below, iterated(f, 1n+h, w, s, cache, tail, good), good)
