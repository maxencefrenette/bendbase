import Base
import ./officer_links.bend as Links
import ./officer_win.bend as Win
import ./fixed_board.bend as Fixed
import ./fixed_target.bend as Check
import ./previous_mover.bend as PreviousMover
import ./move_targets.bend as Targets
import ./pending_edges.bend as J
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

def subtree(right: Bool, g: Graph) -> Graph:
  match right g:
    case False{} Partition{l, _}: l
    case True{} Partition{_, r}: r
    case _ _: Outside{}

def describe(+layout: D.Layout, +old: U32, cache: Lower.Cache, +p: C.Position, +xs: E.Rows) -> Graph:
  +empty = L.no_moves(xs)
  Vertex{Bool.not(empty), Fast.mate(empty, p), D.edges(layout, old, cache, xs)}

def compact(cache: Lower.Cache, p: S.Position, +xs: J.Pending) -> Graph:
  +empty = J.empty(xs)
  Vertex{Bool.not(empty), S.mate(empty, p), Edges.finished(cache, xs)}

def compact_exact(+s: D.Layout, +old: U32, +cache: Lower.Cache, +p: S.Position, +xs: S.Rows, legal: PreviousMover.All(xs)) ->
    {compact(cache, p, Edges.pending(s, old, xs)) == describe(s, old, cache, S.expand(p), S.dense(xs)) : Graph}:
  +empty = S.no_moves(xs)
  %Equal.sym(Bool, J.empty(Edges.pending(s, old, xs)), empty, Edges.empty_exact(s, old, xs)) :
    {Vertex{Bool.not(_), S.mate(_, p), Edges.edges(s, old, cache, xs)} == describe(s, old, cache, S.expand(p), S.dense(xs)) : Graph}
  %S.empty_exact(xs) : {Vertex{Bool.not(empty), S.mate(empty, p), Edges.edges(s, old, cache, xs)} == Vertex{Bool.not(_), Fast.mate(_, S.expand(p)), D.edges(s, old, cache, S.dense(xs))} : Graph}
  %S.mate_exact(empty, p) : {Vertex{Bool.not(empty), S.mate(empty, p), Edges.edges(s, old, cache, xs)} == Vertex{Bool.not(empty), _, D.edges(s, old, cache, S.dense(xs))} : Graph}
  %Edges.exact(s, old, cache, xs, legal) : {Vertex{Bool.not(empty), S.mate(empty, p), Edges.edges(s, old, cache, xs)} == Vertex{Bool.not(empty), S.mate(empty, p), _} : Graph}
  {==}

def single() -> Graph: Vertex{True{}, False{}, D.Fixed{L.Loss{}, D.End{}}}

def settle(won: Bool, full: Graph) -> Graph:
  match won:
    case True{}: single()
    case False{}: full

# Keep S.load inside the second arm. No quiet edges are needed for a
# verified winning capture.
def search(won: Bool, book: Targets.Table, s: D.Layout, k: Addr.Key, cache: Lower.Cache, +p: S.Position) -> Graph:
  match won:
    case True{}: single()
    case False{}: compact(cache, p, Links.load(s, k, book, p))

def searched(+won: Bool, +book: Targets.Table, +s: D.Layout, +k: Addr.Key, +cache: Lower.Cache, valid: Targets.Good(64n, book)) ->
    {search(won, book, s, k, cache, Edges.position(s, k)) ==
     settle(won, compact(cache, Edges.position(s, k), Edges.pending(s, D.raw(s,k), S.rows(Edges.position(s, k))))) : Graph}:
  match won:
    case True{}: {==}
    case False{}:
      +p = Edges.position(s, k)
      Equal.cong(J.Pending, Graph, t => compact(cache, p, t), Links.load(s, k, book, p), Edges.pending(s, D.raw(s,k), S.rows(p)),
        Links.loaded(s, k, book, valid))

def emit(+fast: Bool, book: Targets.Table, +s: D.Layout, +cache: Lower.Cache, +k: Addr.Key, q: Fixed.Target, on: Bool) -> Graph:
  match on:
    case False{}: Outside{}
    case True{}:
      +p = S.sparse(q)
      search(Win.test(cache, p, Win.plan(fast, s, k)), book, s, k, cache, p)

def read(+fast: Bool, book: Targets.Table, +layout: D.Layout, cache: Lower.Cache, +k: Addr.Key, on: Bool) -> Graph:
  emit(fast, book, layout, cache, k, Edges.target(layout, k), on)

def vertex(+fast: Bool, s: D.Layout, cache: Lower.Cache, k: Addr.Key, on: Bool) -> Graph:
  read(fast, Targets.Empty{}, s, cache, k, on)

def prepared(+fast: Bool, +d: Nat, +s: D.Layout, +cache: Lower.Cache, +k: Addr.Key, +on: Bool) ->
    {read(fast, Targets.table(d), s, cache, k, on) == vertex(fast, s, cache, k, on) : Graph}:
  match on:
    case False{}: {==}
    case True{}:
      +p = Edges.position(s, k)
      +won = Win.test(cache, p, Win.plan(fast, s, k))
      +v = vertex(fast, s, cache, k, True{})
      +g = settle(won, compact(cache, p, Edges.pending(s, D.raw(s,k), S.rows(p))))
      Equal.trans(Graph, read(fast, Targets.table(d), s, cache, k, True{}), g, v,
        searched(won, Targets.table(d), s, k, cache, Targets.valid(d)),
        Equal.sym(Graph, v, g, searched(won, Targets.Empty{}, s, k, cache, Unit{})))

def normal(+s: D.Layout, +old: U32, +cache: Lower.Cache, +p: S.Position) ->
    {compact(cache, p, Edges.pending(s, old, S.rows(p))) == describe(s, old, cache, S.expand(p), Fast.all_moves(S.expand(p))) : Graph}:
  %S.rows_exact(p) : {compact(cache, p, Edges.pending(s, old, S.rows(p))) == describe(s, old, cache, S.expand(p), _) : Graph}
  compact_exact(s, old, cache, p, S.rows(p), PreviousMover.rows(p))

def expected(+fast: Bool, +s: D.Layout, +cache: Lower.Cache, +k: Addr.Key, +q: C.Position) -> Graph:
  settle(Win.found(cache, q, Win.plan(fast, s, k)), describe(s, D.raw(s,k), cache, q, Fast.all_moves(q)))

def described(+fast: Bool, +s: D.Layout, +cache: Lower.Cache, +k: Addr.Key) ->
    {vertex(fast, s, cache, k, True{}) == expected(fast, s, cache, k, D.position(s, k, 0n)) : Graph}:
  +p = Edges.position(s, k)
  +q = S.expand(p)
  +won = Win.test(cache, p, Win.plan(fast, s, k))
  +v = vertex(fast, s, cache, k, True{})
  %Edges.decoded(s, k) : {v == expected(fast, s, cache, k, _) : Graph}
  %Win.tested(cache, p, Win.plan(fast, s, k)) : {v == settle(_, describe(s, D.raw(s,k), cache, q, Fast.all_moves(q))) : Graph}
  %normal(s, D.raw(s,k), cache, p) : {v == settle(won, _) : Graph}
  searched(won, Targets.Empty{}, s, k, cache, Unit{})

def grow(+book: Targets.Table, n: Nat, +bit: Addr.Key, +prefix: Addr.Key, +layout: D.Layout, +cache: Lower.Cache) -> Graph:
  match n:
    case 0n:
      +q = Edges.target(layout, prefix)
      emit(True{}, book, layout, cache, prefix, q, Check.active(~W.single, D.candidates(layout, prefix), q))
    case 1n++d:
      +next = Addr.double(bit)
      a b = grow(book, d, next, prefix, layout, cache) grow(book, d, next, Addr.combine(prefix, bit), layout, cache)
      partition(a, b)

def graph(n: Nat, bit: Addr.Key, prefix: Addr.Key, s: D.Layout, cache: Lower.Cache) -> Graph:
  grow(Targets.Empty{}, n, bit, prefix, s, cache)

def partition_equal(+l: Graph, +r: Graph, +a: Graph, +b: Graph, left: {l == a : Graph}, right: {r == b : Graph}) ->
    {partition(l, r) == partition(a, b) : Graph}:
  %left : {partition(l, r) == partition(_, b) : Graph}
  %right : {partition(l, r) == partition(l, _) : Graph}
  {==}

def grown(+size: Nat, +n: Nat, +bit: Addr.Key, +k: Addr.Key, +s: D.Layout, +cache: Lower.Cache) ->
    {grow(Targets.table(size), n, bit, k, s, cache) == graph(n, bit, k, s, cache) : Graph}:
  match n:
    case 0n: prepared(True{}, size, s, cache, k, Edges.enabled(s, k))
    case 1n++d:
      +book = Targets.table(size)
      +next = Addr.double(bit)
      +j = Addr.combine(k, bit)
      partition_equal(grow(book, d, next, k, s, cache), grow(book, d, next, j, s, cache),
        graph(d, next, k, s, cache), graph(d, next, j, s, cache),
        grown(size, d, next, k, s, cache), grown(size, d, next, j, s, cache))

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
  +ok = K.and_left(D.inside(p), PreviousMover.safe(p), D.accepted(D.candidates(layout, k), u => D.allowed(p), yes))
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

def node_correct(+f: Nat, +h: Nat, +layout: D.Layout, +old: U32, +cache: Lower.Cache, +p: C.Position, +xs: E.Rows, +prev: T.Table,
    +no: {W.single(W.pieces(G.clocked(p, h))) == False{} : Bool},
    +moves: {G.rows(h, xs) == V.moves(G.clocked(p, h)) : E.Rows}, valid: Previous(f, layout, h, prev), good: Lower.Good(cache)) ->
    {node(f, h, prev, Bool.not(L.no_moves(xs)), L.in_check(p) && L.no_moves(xs), D.edges(layout, old, cache, xs)) == F.layer(f, G.clocked(p, h)) : L.WDL}:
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
      +result = D.evaluate(n, h, prev, D.edges(layout, old, cache, xs), L.Loss{})
      +eq = Equal.trans(Bool, empty, L.no_moves(G.rows(h, xs)), L.no_moves(V.moves(q)),
        Equal.sym(Bool, L.no_moves(G.rows(h, xs)), empty, G.empty_rows(h, xs)), Equal.cong(E.Rows, Bool, L.no_moves, G.rows(h, xs), V.moves(q), moves))
      steps = Equal.trans(L.WDL, result, F.fold(n, G.rows(h, xs), L.Loss{}), F.fold(n, V.moves(q), L.Loss{}),
        D.correct(layout, old, cache, xs, L.Loss{}, n, h, prev, valid, good), Equal.cong(E.Rows, L.WDL, r => F.fold(n, r, L.Loss{}), G.rows(h, xs), V.moves(q), moves))
      %Equal.sym(L.WDL, F.layer(1n+n, q), F.play(q, u => F.fold(n, V.moves(q), L.Loss{})), large_layer(q, n, no)) :
        {Three.select_score(on, Nat.is_lt(h, 100n), mate, u => result) == _ : L.WDL}
      %eq : {Three.select_score(on, Nat.is_lt(h, 100n), mate, u => result) == V.select(Bool.not(_), q, u => F.fold(n, V.moves(q), L.Loss{})) : L.WDL}
      Three.select_correct(on, Nat.is_lt(h, 100n), mate, q, result, F.fold(n, V.moves(q), L.Loss{}), Three.terminal_clock(p, h, empty, eq), steps)

def shortcut(+fast: Bool, +won: Bool, +k: Addr.Key, +s: D.Layout, +cache: Lower.Cache, +p: C.Position, +f: Nat, +h: Nat, +prev: T.Table,
    eq: {Win.found(cache, p, Win.plan(fast, s, k)) == won : Bool}, valid: Previous(f, s, h, prev), +good: Lower.Good(cache)) ->
    {sweep(f, h, prev, settle(won, describe(s, D.raw(s,k), cache, p, Fast.all_moves(p)))) ==
     sweep(f, h, prev, describe(s, D.raw(s,k), cache, p, Fast.all_moves(p))) : T.Table}:
  match won f:
    case False{} _: {==}
    case True{} 0n:
      +xs = Fast.all_moves(p)
      +proof = Win.score(cache, p, Win.plan(fast, s, k), 0n, h, good, eq)
      %Equal.sym(Bool, L.no_moves(xs), False{}, Win.live(0n, xs, h, proof)) :
        {sweep(0n, h, prev, single()) == T.Uniform{node(0n, h, prev, Bool.not(_), Fast.mate(_, p), D.edges(s, D.raw(s,k), cache, xs))} : T.Table}
      {==}
    case True{} 1n++n:
      +xs = Fast.all_moves(p)
      +empty = L.no_moves(xs)
      +edges = D.edges(s, D.raw(s,k), cache, xs)
      +best = F.fold(n, G.rows(h, xs), L.Loss{})
      +proof = Win.score(cache, p, Win.plan(fast, s, k), n, h, good, eq)
      %Equal.sym(Bool, empty, False{}, Win.live(n, xs, h, proof)) :
        {T.Uniform{L.Win{}} == T.Uniform{node(1n+n, h, prev, Bool.not(_), Fast.mate(empty, p), edges)} : T.Table}
      %Equal.sym(L.WDL, D.evaluate(n, h, prev, edges, L.Loss{}), best, D.correct(s, D.raw(s,k), cache, xs, L.Loss{}, n, h, prev, valid, good)) :
        {T.Uniform{L.Win{}} == T.Uniform{_} : T.Table}
      %Win.best(n, xs, h, proof) : {T.Uniform{_} == T.Uniform{best} : T.Table}
      {==}

def vertex_correct(+fast: Bool, +on: Bool, +layout: D.Layout, +cache: Lower.Cache, +k: Addr.Key, +f: Nat, +h: Nat, +prev: T.Table,
                   +yes: {D.enabled(layout, k) == on : Bool}, +valid: Previous(f, layout, h, prev), +good: Lower.Good(cache)) ->
    {sweep(f, h, prev, vertex(fast, layout, cache, k, on)) == T.Uniform{D.slot(layout, f, h, k)} : T.Table}:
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
      %Equal.sym(Graph, vertex(fast, layout, cache, k, True{}), expected(fast, layout, cache, k, p), described(fast, layout, cache, k)) :
        {sweep(f, h, prev, _) == T.Uniform{D.slot(layout, f, h, k)} : T.Table}
      %Equal.sym(T.Table, sweep(f, h, prev, expected(fast, layout, cache, k, p)), sweep(f, h, prev, describe(layout, D.raw(layout,k), cache, p, xs)),
        shortcut(fast, Win.found(cache, p, Win.plan(fast, layout, k)), k, layout, cache, p, f, h, prev, {==}, valid, good)) :
        {_ == T.Uniform{D.slot(layout, f, h, k)} : T.Table}
      %Equal.sym(L.WDL, D.slot(layout, f, h, k), F.layer(f, D.position(layout, k, h)), D.active_slot(layout, k, f, h, yes)) :
        {sweep(f, h, prev, describe(layout, D.raw(layout,k), cache, p, xs)) == T.Uniform{_} : T.Table}
      %D.reclock(layout, k, h) : {sweep(f, h, prev, describe(layout, D.raw(layout,k), cache, p, xs)) == T.Uniform{F.layer(f, _)} : T.Table}
      +empty = L.no_moves(xs)
      %Equal.sym(Bool, Fast.mate(empty, p), L.in_check(p) && empty, Fast.mate_exact(empty, p)) :
        {T.Uniform{node(f, h, prev, Bool.not(empty), _, D.edges(layout, D.raw(layout,k), cache, xs))} == T.Uniform{F.layer(f, q)} : T.Table}
      Equal.cong(L.WDL, T.Table, v => T.Uniform{v}, node(f, h, prev, Bool.not(L.no_moves(xs)), L.in_check(p) && L.no_moves(xs), D.edges(layout, D.raw(layout,k), cache, xs)),
        F.layer(f, q), node_correct(f, h, layout, D.raw(layout,k), cache, p, xs, prev, big, G.all_moves(p, h), valid, good))

def swept(+n: Nat, +bit: Addr.Key, +prefix: Addr.Key, +layout: D.Layout, +cache: Lower.Cache, +f: Nat, +h: Nat, +prev: T.Table,
          +valid: Previous(f, layout, h, prev), +good: Lower.Good(cache)) ->
    T.Good(D.slot(layout, f, h), n, bit, prefix, sweep(f, h, prev, graph(n, bit, prefix, layout, cache))):
  match n:
    case 0n: vertex_correct(True{}, Edges.enabled(layout, prefix), layout, cache, prefix, f, h, prev, Equal.sym(Bool, Edges.enabled(layout, prefix), D.enabled(layout, prefix), Edges.enabled_exact(layout, prefix)), valid, good)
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
