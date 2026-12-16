import Base
import ./graph_profiles.bend as Q
import ./clock_profile.bend as Clock
import ./pawn_links.bend as Links
import ./pawn_win.bend as Win
import ./fixed_board.bend as Fixed
import ./fixed_target.bend as Check
import ./previous_mover.bend as PreviousMover
import ./move_targets.bend as Targets
import ./pending_edges.bend as J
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
import ./pawn_sparse_index.bend as Sparse
import ./pawn_sparse.bend as Edges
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

def describe(+w: Nat, +s: I.Layout, path: D.Route, cache: B.Stock, +p: C.Position, +xs: E.Rows) -> Graph.Graph:
  +empty = L.no_moves(xs)
  Graph.Vertex{Bool.not(empty), Fast.mate(empty, p), D.edges(w, s, path, cache, xs)}

def compact(stock: B.Stock, p: S.Position, +xs: J.Pending) -> Graph.Graph:
  +empty = J.empty(xs)
  Graph.Vertex{Bool.not(empty), S.mate(empty, p), Edges.finished(stock, xs)}

def compact_exact(+w: Nat, +c: Bool, +s: PI.Layout, +path: D.Route, +stock: B.Stock, +p: S.Position, +xs: S.Rows, legal: PreviousMover.All(xs), base: B.Sound(stock)) ->
    {compact(stock, p, Edges.pending(w, c, s, path, xs)) == describe(w, Sparse.layout(c, s), path, stock, S.expand(p), S.dense(xs)) : Graph.Graph}:
  +l = Sparse.layout(c, s)
  +empty = S.no_moves(xs)
  %Equal.sym(Bool, J.empty(Edges.pending(w, c, s, path, xs)), empty, Edges.empty_exact(w, c, s, path, xs)) :
    {Graph.Vertex{Bool.not(_), S.mate(_, p), Edges.edges(w, c, s, path, stock, xs)} == describe(w, l, path, stock, S.expand(p), S.dense(xs)) : Graph.Graph}
  %S.empty_exact(xs) : {Graph.Vertex{Bool.not(empty), S.mate(empty, p), Edges.edges(w, c, s, path, stock, xs)} == Graph.Vertex{Bool.not(_), Fast.mate(_, S.expand(p)), D.edges(w, l, path, stock, S.dense(xs))} : Graph.Graph}
  %S.mate_exact(empty, p) : {Graph.Vertex{Bool.not(empty), S.mate(empty, p), Edges.edges(w, c, s, path, stock, xs)} == Graph.Vertex{Bool.not(empty), _, D.edges(w, l, path, stock, S.dense(xs))} : Graph.Graph}
  %Edges.exact(w, c, s, path, stock, xs, legal, base) : {Graph.Vertex{Bool.not(empty), S.mate(empty, p), Edges.edges(w, c, s, path, stock, xs)} == Graph.Vertex{Bool.not(empty), S.mate(empty, p), _} : Graph.Graph}
  {==}

# Keep just one proven winning reset. This is a legal witness for the
# same value at every layer and needs no quiet predecessors of its own.
def search(won: Bool, book: Targets.Table, w: Nat, c: Bool, s: PI.Layout, k: Addr.Key, stock: B.Stock, +p: S.Position) -> Graph.Graph:
  match won:
    case True{}: Graph.single()
    case False{}: compact(stock, p, Links.load(w, c, s, k, book, p))

def searched(+won: Bool, +book: Targets.Table, +w: Nat, +c: Bool, +s: PI.Layout, +k: Addr.Key, +ep: U32,
    +stock: B.Stock, valid: Targets.Good(64n, book)) ->
    {search(won, book, w, c, s, k, stock, Sparse.position(c, s, k, ep)) ==
     Graph.settle(won, compact(stock, Sparse.position(c, s, k, ep), Edges.pending(w, c, s, D.plan(Sparse.layout(c,s),k), S.rows(Sparse.position(c, s, k, ep))))) : Graph.Graph}:
  match won:
    case True{}: {==}
    case False{}:
      +p = Sparse.position(c, s, k, ep)
      Equal.cong(J.Pending, Graph.Graph, t => compact(stock, p, t), Links.load(w, c, s, k, book, p), Edges.pending(w, c, s, D.plan(Sparse.layout(c,s),k), S.rows(p)),
        Links.loaded(w, c, s, k, ep, book, valid))

def emit(+fast: Bool, book: Targets.Table, w: Nat, +c: Bool, +s: PI.Layout, ep: U32, +stock: B.Stock, +k: Addr.Key, q: Fixed.Target, on: Bool) -> Graph.Graph:
  match q on:
    case _ False{}: Graph.Outside{}
    case Fixed.Target{b, v, r, _} True{}:
      +p = {S.Pos{Fixed.as4(b), v, r, ep, 0n} : S.Position}
      search(Win.test(stock, p, Win.plan(Sparse.layout(c, s), fast, k)), book, w, c, s, k, stock, p)

def fixed(+fast: Bool, book: Targets.Table, w: Nat, +c: Bool, +s: PI.Layout, ep: U32, stock: B.Stock, +k: Addr.Key) -> Graph.Graph:
  emit(fast, book, w, c, s, ep, stock, k, Sparse.target(c, s, k, 64), True{})

def normal(+w: Nat, +c: Bool, +s: PI.Layout, +path: D.Route, +stock: B.Stock, +p: S.Position, base: B.Sound(stock)) ->
    {compact(stock, p, Edges.pending(w, c, s, path, S.rows(p))) == describe(w, Sparse.layout(c, s), path, stock, S.expand(p), Fast.all_moves(S.expand(p))) : Graph.Graph}:
  +l = Sparse.layout(c, s)
  %S.rows_exact(p) : {compact(stock, p, Edges.pending(w, c, s, path, S.rows(p))) == describe(w, l, path, stock, S.expand(p), _) : Graph.Graph}
  compact_exact(w, c, s, path, stock, p, S.rows(p), PreviousMover.rows(p), base)

def expected(+fast: Bool, +w: Nat, +l: I.Layout, +stock: B.Stock, +k: Addr.Key, +q: C.Position) -> Graph.Graph:
  Graph.settle(Win.found(stock, q, Win.plan(l, fast, k)), describe(w, l, D.plan(l,k), stock, q, Fast.all_moves(q)))

def fixed_exact(+fast: Bool, +w: Nat, +c: Bool, +s: PI.Layout, +ep: U32, +stock: B.Stock, +k: Addr.Key, +good: B.Sound(stock)) ->
    {fixed(fast, Targets.Empty{}, w, c, s, ep, stock, k) == expected(fast, w, Sparse.layout(c, s), stock, k, I.position(Sparse.layout(c, s), k, ep, 0n)) : Graph.Graph}:
  +p = Sparse.position(c, s, k, ep)
  +l = Sparse.layout(c, s)
  +ok = Win.test(stock, p, Win.plan(Sparse.layout(c, s), fast, k))
  +q = S.expand(p)
  %Sparse.decoded(c, s, k, ep) : {fixed(fast, Targets.Empty{}, w, c, s, ep, stock, k) == expected(fast, w, l, stock, k, _) : Graph.Graph}
  %Win.tested(stock, p, Win.plan(l, fast, k), good) : {fixed(fast, Targets.Empty{}, w, c, s, ep, stock, k) == Graph.settle(_, describe(w, l, D.plan(l,k), stock, q, Fast.all_moves(q))) : Graph.Graph}
  %normal(w, c, s, D.plan(l,k), stock, p, good) : {fixed(fast, Targets.Empty{}, w, c, s, ep, stock, k) == Graph.settle(ok, _) : Graph.Graph}
  searched(ok, Targets.Empty{}, w, c, s, k, ep, stock, Unit{})

def active(+fast: Bool, book: Targets.Table, +w: Nat, +s: I.Layout, ep: U32, cache: B.Stock, +k: Addr.Key) -> Graph.Graph:
  match s:
    case I.Layout{c, I.FixedPawns{p}}: fixed(fast, book, w, c, p, ep, cache, k)
    case I.Layout{_, I.Grouped{_, _}}:
      +p = I.position(s, k, ep, 0n)
      describe(w, s, D.plan(s,k), cache, p, Fast.all_moves(p))

def active_exact(+fast: Bool, +w: Nat, +s: I.Layout, +ep: U32, +cache: B.Stock, +k: Addr.Key, good: B.Sound(cache)) ->
    {active(fast, Targets.Empty{}, w, s, ep, cache, k) == expected(fast, w, s, cache, k, I.position(s, k, ep, 0n)) : Graph.Graph}:
  match s:
    case I.Layout{+c, I.FixedPawns{+p}}: fixed_exact(fast, w, c, p, ep, cache, k, good)
    case I.Layout{_, I.Grouped{_, _}}: {==}

def enabled(+s: I.Layout, +k: Addr.Key) -> Bool:
  match s:
    case I.Layout{c, I.FixedPawns{p}}: Sparse.enabled(c, p, k)
    case I.Layout{_, I.Grouped{_, _}}: I.enabled(s, k)

def enabled_exact(+s: I.Layout, +k: Addr.Key) -> {enabled(s, k) == I.enabled(s, k) : Bool}:
  match s:
    case I.Layout{+c, I.FixedPawns{+p}}: Sparse.enabled_exact(c, p, k)
    case I.Layout{_, I.Grouped{_, _}}: {==}

def read(+fast: Bool, book: Targets.Table, w: Nat, s: I.Layout, ep: U32, cache: B.Stock, k: Addr.Key, on: Bool) -> Graph.Graph:
  match on:
    case False{}: Graph.Outside{}
    case True{}: active(fast, book, w, s, ep, cache, k)

def vertex(+fast: Bool, w: Nat, s: I.Layout, ep: U32, cache: B.Stock, k: Addr.Key, on: Bool) -> Graph.Graph:
  read(fast, Targets.Empty{}, w, s, ep, cache, k, on)

def prepared(+fast: Bool, +book: Targets.Table, +on: Bool, +w: Nat, +s: I.Layout, +ep: U32, +cache: B.Stock, +k: Addr.Key, valid: Targets.Good(64n, book)) ->
    {read(fast, book, w, s, ep, cache, k, on) == vertex(fast, w, s, ep, cache, k, on) : Graph.Graph}:
  match on s:
    case False{} _: {==}
    case True{} I.Layout{_, I.Grouped{_, _}}: {==}
    case True{} I.Layout{+c, I.FixedPawns{+l}}:
      +p = Sparse.position(c, l, k, ep)
      +won = Win.test(cache, p, Win.plan(s, fast, k))
      +v = vertex(fast, w, s, ep, cache, k, True{})
      +g = Graph.settle(won, compact(cache, p, Edges.pending(w, c, l, D.plan(Sparse.layout(c,l),k), S.rows(p))))
      Equal.trans(Graph.Graph, read(fast, book, w, s, ep, cache, k, True{}), g, v,
        searched(won, book, w, c, l, k, ep, cache, valid),
        Equal.sym(Graph.Graph, v, g, searched(won, Targets.Empty{}, w, c, l, k, ep, cache, Unit{})))

# Test and expand the same decoded placement. En passant changes the
# available moves but has no effect on the previous mover's safety.
def entry(+fast: Bool, book: Targets.Table, w: Nat, +s: I.Layout, ep: U32, cache: B.Stock, +k: Addr.Key) -> Graph.Graph:
  match s:
    case I.Layout{+c, I.FixedPawns{+l}}:
      +q = Sparse.target(c, l, k, 64)
      emit(fast, book, w, c, l, ep, cache, k, q, Check.active(~PV.legacy, Sparse.candidate(c, l, k), q))
    case I.Layout{_, I.Grouped{_, _}}: read(fast, book, w, s, ep, cache, k, enabled(s, k))

def emitted(+fast: Bool, +book: Targets.Table, +w: Nat, +c: Bool, +l: PI.Layout, +ep: U32, +cache: B.Stock, +k: Addr.Key, +on: Bool) ->
    {emit(fast, book, w, c, l, ep, cache, k, Sparse.target(c, l, k, 64), on) == read(fast, book, w, Sparse.layout(c, l), ep, cache, k, on) : Graph.Graph}:
  match on:
    case False{}: {==}
    case True{}: {==}

def entry_exact(+fast: Bool, +book: Targets.Table, +w: Nat, +s: I.Layout, +ep: U32, +cache: B.Stock, +k: Addr.Key) ->
    {entry(fast, book, w, s, ep, cache, k) == read(fast, book, w, s, ep, cache, k, enabled(s, k)) : Graph.Graph}:
  match s:
    case I.Layout{+c, I.FixedPawns{+l}}: emitted(fast, book, w, c, l, ep, cache, k, enabled(s, k))
    case I.Layout{_, I.Grouped{_, _}}: {==}

# The proposed profile guides the move order only. The proof below
# holds for any guide, including the constant one used without a proposal.
def always() -> Q.Ranks: Q.Rank{Clock.WinIn{0n}}

def grow(+book: Targets.Table, n: Nat, +guide: Q.Ranks, +bit: Addr.Key, +prefix: Addr.Key, +w: Nat, +s: I.Layout, +ep: U32, +cache: B.Stock) -> Graph.Graph:
  match n:
    case 0n: entry(Q.immediate(guide), book, w, s, ep, cache, prefix)
    case 1n++d:
      +next = Addr.double(bit)
      left right = grow(book, d, Q.child(False{}, guide), next, prefix, w, s, ep, cache) grow(book, d, Q.child(True{}, guide), next, Addr.combine(prefix, bit), w, s, ep, cache)
      Graph.partition(left, right)

def graph(+guide: Q.Ranks, n: Nat, bit: Addr.Key, prefix: Addr.Key, +w: Nat, s: I.Layout, ep: U32, cache: B.Stock) -> Graph.Graph:
  grow(Targets.table(Nat.min(w, 6n)), n, guide, bit, prefix, w, s, ep, cache)

def singleton(+guide: Q.Ranks, +bit: Addr.Key, +prefix: Addr.Key, +w: Nat, +s: I.Layout, +ep: U32, +cache: B.Stock) ->
    {graph(guide, 0n, bit, prefix, w, s, ep, cache) == vertex(Q.immediate(guide), w, s, ep, cache, prefix, enabled(s, prefix)) : Graph.Graph}:
  +book = Targets.table(Nat.min(w, 6n))
  %Equal.sym(Graph.Graph, entry(Q.immediate(guide), book, w, s, ep, cache, prefix), read(Q.immediate(guide), book, w, s, ep, cache, prefix, enabled(s, prefix)),
    entry_exact(Q.immediate(guide), book, w, s, ep, cache, prefix)) :
    {_ == vertex(Q.immediate(guide), w, s, ep, cache, prefix, enabled(s, prefix)) : Graph.Graph}
  prepared(Q.immediate(guide), book, enabled(s, prefix), w, s, ep, cache, prefix, Targets.valid(Nat.min(w, 6n)))

# The move targets depend on the source square and piece, not on a
# pawn placement. A single prepared table can serve the whole group.
def grown(+book: Targets.Table, +n: Nat, +guide: Q.Ranks, +bit: Addr.Key, +k: Addr.Key, +w: Nat, +s: I.Layout, +ep: U32, +cache: B.Stock,
          +valid: Targets.Good(64n, book)) ->
    {grow(book, n, guide, bit, k, w, s, ep, cache) == graph(guide, n, bit, k, w, s, ep, cache) : Graph.Graph}:
  match n:
    case 0n:
      +on = enabled(s, k)
      +v = vertex(Q.immediate(guide), w, s, ep, cache, k, on)
      +g = graph(guide, 0n, bit, k, w, s, ep, cache)
      %Equal.sym(Graph.Graph, entry(Q.immediate(guide), book, w, s, ep, cache, k), read(Q.immediate(guide), book, w, s, ep, cache, k, on),
        entry_exact(Q.immediate(guide), book, w, s, ep, cache, k)) : {_ == g : Graph.Graph}
      Equal.trans(Graph.Graph, read(Q.immediate(guide), book, w, s, ep, cache, k, on), v, g,
        prepared(Q.immediate(guide), book, on, w, s, ep, cache, k, valid), Equal.sym(Graph.Graph, g, v, singleton(guide, bit, k, w, s, ep, cache)))
    case 1n++d:
      +next = Addr.double(bit)
      +other = Addr.combine(k, bit)
      +l = grow(book, d, Q.child(False{}, guide), next, k, w, s, ep, cache)
      +r = grow(book, d, Q.child(True{}, guide), next, other, w, s, ep, cache)
      %grown(book, d, Q.child(False{}, guide), next, k, w, s, ep, cache, valid) :
        {Graph.partition(l, r) == Graph.partition(_, graph(Q.child(True{}, guide), d, next, other, w, s, ep, cache)) : Graph.Graph}
      %grown(book, d, Q.child(True{}, guide), next, other, w, s, ep, cache, valid) : {Graph.partition(l, r) == Graph.partition(l, _) : Graph.Graph}
      {==}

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
  +p = I.position(s, k, 64, 0n)
  +ok = K.and_left(I.available(s, k, p), PreviousMover.safe(p), Four.accepted(I.candidate(s, k), u => I.allowed(s, k, p), yes))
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

def node_correct(+w: Nat, +s: I.Layout, +path: D.Route, +cache: B.Stock, +p: C.Position, +xs: E.Rows, +h: Nat, +prev: T.Table,
    big: {PV.legacy(W.pieces(G.clocked(p, h))) == False{} : Bool}, +under: {Nat.is_lt(h, 100n) == True{} : Bool},
    +moves: {G.rows(h, xs) == V.moves(G.clocked(p, h)) : E.Rows}, valid: B.Valid(w, s, 64, 1n+h, prev), good: B.Sound(cache)) ->
    {node(h, prev, Bool.not(L.no_moves(xs)), L.in_check(p) && L.no_moves(xs), D.edges(w, s, path, cache, xs)) == PV.value(G.clocked(p, h)) : L.WDL}:
  +q = G.clocked(p, h)
  +empty = L.no_moves(xs)
  +on = Bool.not(empty)
  +mate = L.in_check(p) && empty
  +v = D.evaluate(h, prev, D.edges(w, s, path, cache, xs), L.Loss{})
  +eq = Equal.trans(Bool, empty, L.no_moves(G.rows(h, xs)), L.no_moves(V.moves(q)), Equal.sym(Bool, L.no_moves(G.rows(h, xs)), empty, G.empty_rows(h, xs)),
    Equal.cong(E.Rows, Bool, L.no_moves, G.rows(h, xs), V.moves(q), moves))
  steps = Equal.trans(L.WDL, v, D.best(G.rows(h, xs), L.Loss{}), D.best(V.moves(q), L.Loss{}), D.correct(w, s, path, cache, xs, L.Loss{}, h, prev, valid, good),
    Equal.cong(E.Rows, L.WDL, rs => D.best(rs, L.Loss{}), G.rows(h, xs), V.moves(q), moves))
  below = Equal.trans(Bool, Nat.is_lt(C.clock(q), 100n), Nat.is_lt(h, 100n), True{},
    Equal.cong(Nat, Bool, j => Nat.is_lt(j, 100n), C.clock(q), h, G.time(p, h)), under)
  %Equal.sym(L.WDL, PV.value(q), V.select(Bool.not(L.no_moves(V.moves(q))), q, u => D.best(V.moves(q), L.Loss{})), expanded(q, big, below)) :
    {Three.select_score(on, Nat.is_lt(h, 100n), mate, u => v) == _ : L.WDL}
  %eq : {Three.select_score(on, Nat.is_lt(h, 100n), mate, u => v) == V.select(Bool.not(_), q, u => D.best(V.moves(q), L.Loss{})) : L.WDL}
  Three.select_correct(on, Nat.is_lt(h, 100n), mate, q, v, D.best(V.moves(q), L.Loss{}), Three.terminal_clock(p, h, empty, eq), steps)

def shortcut(+fast: Bool, +won: Bool, +k: Addr.Key, +w: Nat, +s: I.Layout, +cache: B.Stock, +p: C.Position, +h: Nat, +prev: T.Table,
    eq: {Win.found(cache, p, Win.plan(s, fast, k)) == won : Bool}, valid: B.Valid(w, s, 64, 1n+h, prev), +good: B.Sound(cache)) ->
    {sweep(h, prev, Graph.settle(won, describe(w, s, D.plan(s,k), cache, p, Fast.all_moves(p)))) ==
     sweep(h, prev, describe(w, s, D.plan(s,k), cache, p, Fast.all_moves(p))) : T.Table}:
  match won:
    case False{}: {==}
    case True{}:
      +xs = Fast.all_moves(p)
      +empty = L.no_moves(xs)
      +edges = D.edges(w, s, D.plan(s,k), cache, xs)
      +best = D.best(G.rows(h, xs), L.Loss{})
      +proof = Win.score(cache, p, Win.plan(s, fast, k), h, good, eq)
      %Equal.sym(Bool, empty, False{}, Win.live(xs, h, proof)) :
        {T.Uniform{L.Win{}} == T.Uniform{node(h, prev, Bool.not(_), Fast.mate(empty, p), edges)} : T.Table}
      %Equal.sym(L.WDL, D.evaluate(h, prev, edges, L.Loss{}), best, D.correct(w, s, D.plan(s,k), cache, xs, L.Loss{}, h, prev, valid, good)) :
        {T.Uniform{L.Win{}} == T.Uniform{_} : T.Table}
      %Win.best(xs, h, proof) : {T.Uniform{_} == T.Uniform{best} : T.Table}
      {==}

def vertex_correct(+fast: Bool, +on: Bool, +w: Nat, +s: I.Layout, +ep: U32, +cache: B.Stock, +k: Addr.Key, +h: Nat, +prev: T.Table,
    +yes: {I.enabled(s, k) == on : Bool}, under: {Nat.is_lt(h, 100n) == True{} : Bool}, +valid: B.Valid(w, s, 64, 1n+h, prev), +good: B.Sound(cache)) ->
    {sweep(h, prev, vertex(fast, w, s, ep, cache, k, on)) == T.Uniform{B.slot(s, ep, h, k)} : T.Table}:
  match on:
    case False{}:
      %Equal.sym(Bool, I.enabled(s, k), False{}, yes) : {T.Uniform{L.Draw{}} == T.Uniform{Four.stored(_, u => PV.value(I.position(s, k, ep, h)))} : T.Table}
      {==}
    case True{}:
      +p = I.position(s, k, ep, 0n)
      +xs = V.moves(p)
      +q = G.clocked(p, h)
      %Equal.sym(Graph.Graph, active(fast, Targets.Empty{}, w, s, ep, cache, k), expected(fast, w, s, cache, k, p), active_exact(fast, w, s, ep, cache, k, good)) :
        {sweep(h, prev, _) == T.Uniform{B.slot(s, ep, h, k)} : T.Table}
      %Equal.sym(T.Table, sweep(h, prev, expected(fast, w, s, cache, k, p)), sweep(h, prev, describe(w, s, D.plan(s,k), cache, p, xs)),
         shortcut(fast, Win.found(cache, p, Win.plan(s, fast, k)), k, w, s, cache, p, h, prev, {==}, valid, good)) :
        {_ == T.Uniform{B.slot(s, ep, h, k)} : T.Table}
      %Equal.sym(L.WDL, B.slot(s, ep, h, k), PV.value(I.position(s, k, ep, h)), B.active(s, ep, h, k, yes)) :
        {sweep(h, prev, describe(w, s, D.plan(s,k), cache, p, xs)) == T.Uniform{_} : T.Table}
      +empty = L.no_moves(xs)
      %Equal.sym(Bool, Fast.mate(empty, p), L.in_check(p) && empty, Fast.mate_exact(empty, p)) :
        {T.Uniform{node(h, prev, Bool.not(empty), _, D.edges(w, s, D.plan(s,k), cache, xs))} == T.Uniform{PV.value(I.position(s, k, ep, h))} : T.Table}
      Equal.cong(L.WDL, T.Table, v => T.Uniform{v}, node(h, prev, Bool.not(L.no_moves(xs)), L.in_check(p) && L.no_moves(xs), D.edges(w, s, D.plan(s,k), cache, xs)),
        PV.value(q), node_correct(w, s, D.plan(s,k), cache, p, xs, h, prev, large(s, k, ep, h, yes), under, G.all_moves(p, h), valid, good))

def swept(+n: Nat, +guide: Q.Ranks, +bit: Addr.Key, +prefix: Addr.Key, +w: Nat, +s: I.Layout, +ep: U32, +cache: B.Stock, +h: Nat, +prev: T.Table,
          +under: {Nat.is_lt(h, 100n) == True{} : Bool}, +valid: B.Valid(w, s, 64, 1n+h, prev), +good: B.Sound(cache)) ->
    T.Good(B.slot(s, ep, h), n, bit, prefix, sweep(h, prev, graph(guide, n, bit, prefix, w, s, ep, cache))):
  match n:
    case 0n:
      +on = enabled(s, prefix)
      %Equal.sym(Graph.Graph, graph(guide, 0n, bit, prefix, w, s, ep, cache), vertex(Q.immediate(guide), w, s, ep, cache, prefix, on),
        singleton(guide, bit, prefix, w, s, ep, cache)) :
        T.Good(B.slot(s, ep, h), 0n, bit, prefix, sweep(h, prev, _))
      vertex_correct(Q.immediate(guide), enabled(s, prefix), w, s, ep, cache, prefix, h, prev, Equal.sym(Bool, enabled(s, prefix), I.enabled(s, prefix), enabled_exact(s, prefix)), under, valid, good)
    case 1n++d:
      +next = Addr.double(bit)
      +right = Addr.combine(prefix, bit)
      +l = graph(Q.child(False{}, guide), d, next, prefix, w, s, ep, cache)
      +r = graph(Q.child(True{}, guide), d, next, right, w, s, ep, cache)
      %Equal.sym(T.Table, sweep(h, prev, Graph.partition(l, r)), T.join(sweep(h, prev, l), sweep(h, prev, r)), partition_sweep(h, prev, l, r)) :
        T.Good(B.slot(s, ep, h), 1n+d, bit, prefix, _)
      T.children(B.slot(s, ep, h), d, bit, prefix, sweep(h, prev, graph(Q.child(False{}, guide), d, next, prefix, w, s, ep, cache)),
        sweep(h, prev, graph(Q.child(True{}, guide), d, next, right, w, s, ep, cache)), swept(d, Q.child(False{}, guide), next, prefix, w, s, ep, cache, h, prev, under, valid, good),
        swept(d, Q.child(True{}, guide), next, right, w, s, ep, cache, h, prev, under, valid, good))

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

def iterated(+guide: Q.Ranks, +n: Nat, +h: Nat, +w: Nat, +s: I.Layout, +cache: B.Stock, +fits: {horizon(n, h) == True{} : Bool}, +good: B.Sound(cache)) ->
    B.Valid(w, s, 64, h, layers(n, h, graph(guide, w, Addr.one(), Addr.zero(), w, s, 64, cache))):
  match n:
    case 0n: cutoff(w, Addr.one(), Addr.zero(), s, h, Graph.not_true(Nat.is_lt(h, 100n), fits))
    case 1n++f:
      below = K.and_left(Nat.is_lt(h, 100n), horizon(f, 1n+h), fits)
      tail = K.and_right(Nat.is_lt(h, 100n), horizon(f, 1n+h), fits)
      swept(w, guide, Addr.one(), Addr.zero(), w, s, 64, cache, h, layers(f, 1n+h, graph(guide, w, Addr.one(), Addr.zero(), w, s, 64, cache)), below, iterated(guide, f, 1n+h, w, s, cache, tail, good), good)
