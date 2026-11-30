import Base
import ../laws/move_rules.bend as C
import ../laws/laws.bend as L
import ./three_man_value.bend as V
import ./three_man_index.bend as I
import ./kvk_move.bend as Move
import ./move_exact.bend as E
import ./three_man_edges.bend as D
import ./three_man_graph.bend as G
import ./three_man_move.bend as M
import ./three_man_moves_fast.bend as Fast

type Entry is Data:
  Row{key: U32, result: L.WDL}

type Table is Data:
  EmptyTable{}
  Leaf{entry: Entry}
  Branch{left: Table, right: Table}

# Bits are consumed from least to most significant, in the same order
# used to generate the two halves. An empty table represents depth zero.
def select_branch(high: Bool, left: Unit -> Maybe<&2, Entry>, right: Unit -> Maybe<&2, Entry>) -> Maybe<&2, Entry>:
  match high:
    case False{}: left(Unit{})
    case True{}: right(Unit{})

def find(table: Table, +k: U32) -> Maybe<&2, Entry>:
  match table:
    case EmptyTable{}: None{}
    case Leaf{entry}: Some{entry}
    case Branch{left, right}: select_branch(I.bit(k, 1), _ => find(left, U32.shr(k)), _ => find(right, U32.shr(k)))

def resolve(+p: C.Position, +q: C.Position, f: Nat, v: L.WDL, match_key: Maybe<&2, {p == q : C.Position}>) -> L.WDL:
  match match_key:
    case None{}: V.at_depth(f, p)
    case Some{_}: v

def read(+f: Nat, +h: Nat, +p: C.Position, row: Maybe<&2, Entry>) -> L.WDL:
  match row:
    case None{}: V.at_depth(f, p)
    case Some{Row{+k, v}}:
      +q = I.position(k, h)
      resolve(p, q, f, v, I.same(p, q))

def cached(+f: Nat, h: Nat, table: Table, +p: C.Position) -> L.WDL:
  read(f, h, p, find(table, I.key(p)))

# The first sweep reads the implicit draw layer at the fifty-move limit.
def horizon(+h: Nat, +k: U32, below: Bool) -> L.WDL:
  match below:
    case False{}: L.Draw{}
    case True{}: V.terminal(I.position(k, h))

def missing(f: Nat, +h: Nat, +k: U32) -> L.WDL:
  match f:
    case 0n: horizon(h, k, Nat.is_lt(h, 100n))
    case 1n+n: V.at_depth(1n+n, I.position(k, h))

def key_hit(+f: Nat, +h: Nat, +k: U32, v: L.WDL, same: Bool) -> L.WDL:
  match same:
    case False{}: missing(f, h, k)
    case True{}: v

def key_read(+f: Nat, +h: Nat, +k: U32, row: Maybe<&2, Entry>) -> L.WDL:
  match row:
    case None{}: missing(f, h, k)
    case Some{Row{stored, v}}: key_hit(f, h, k, v, U32.is_eq(k, stored))

def edge_value(+f: Nat, +h: Nat, +t: Table, e: D.Edge) -> L.WDL:
  match e:
    case D.Fixed{v}: v
    case D.Indexed{+k}: key_read(f, 1n+h, k, find(t, k))
    case D.Other{q, zero}: V.at_depth(f, G.clocked(q, C.next_clock(h, zero)))

def best_edges(+f: Nat, +h: Nat, +t: Table, xs: List<&2, D.Edge>, acc: L.WDL) -> L.WDL:
  match xs:
    case Nil{}: acc
    case e <> rest: best_edges(f, h, t, rest, L.better(acc, L.flip(edge_value(f, h, t, e))))

type Node is Data:
  Position{key: U32, live: Bool, mate: Bool, edges: List<&2, D.Edge>}

type Graph is Data:
  Unused{}
  Vertex{node: Node}
  Partition{left: Graph, right: Graph}

def describe(+k: U32, +p: C.Position, +xs: E.Rows) -> Node:
  +empty = L.no_moves(xs)
  Position{k, M.active(p) && Bool.not(empty), L.in_check(p) && empty, D.edges(xs)}

def possible_rights(k: U32, rights: U32) -> Bool:
  match rights:
    case 0: True{}
    case +r: U32.is_eq(r, I.rook_right(k))

def distinct(+k: U32) -> Bool:
  +white = U32.and(k, 63)
  +black = U32.and(U32.shrn(k, 6n), 63)
  +extra = U32.and(U32.shrn(k, 12n), 63)
  U32.is_ne(white, black) && U32.is_ne(white, extra) && U32.is_ne(black, extra) && possible_rights(k, I.rights(k))

def vertex(+k: U32, used: Bool) -> Graph:
  match used:
    case False{}: Unused{}
    case True{}:
      +p = I.position(k, 0n)
      Vertex{describe(k, p, Fast.moves(p, 64n))}

# Once all twenty placement bits are set, an ordinary leaf suffices if
# neither player can retain a right. The stored full key guards every read.
def ordinary_leaf(depth: Nat, bit: U32, prefix: U32) -> Bool:
  match depth bit:
    case 1n+_ 1048576: U32.is_eq(I.rook_right(prefix), 0)
    case _ _: False{}

def graph_from(depth: Nat, +bit: U32, +prefix: U32, done: Bool) -> Graph:
  match depth done:
    case 0n _: vertex(prefix, distinct(prefix))
    case 1n+_ True{}: vertex(prefix, distinct(prefix))
    case 1n++n False{}:
      +next = U32.shl(bit)
      +right = U32.or(prefix, bit)
      a b = graph_from(n, next, prefix, ordinary_leaf(n, next, prefix)) graph_from(n, next, right, ordinary_leaf(n, next, right))
      Partition{a, b}

def graph(+depth: Nat, +bit: U32, +prefix: U32) -> Graph:
  graph_from(depth, bit, prefix, ordinary_leaf(depth, bit, prefix))

def select_score(live: Bool, below: Bool, mate: Bool, next: Unit -> L.WDL) -> L.WDL:
  match live:
    case True{}: next(Unit{})
    case False{}: V.terminal_value(below, mate)

def evaluate(+f: Nat, +h: Nat, +prev: Table, node: Node) -> Entry:
  match node:
    case Position{k, on, mate, xs}:
      Row{k, select_score(on, Nat.is_lt(h, 100n), mate, u => best_edges(f, h, prev, xs, L.Loss{}))}

def sweep(+f: Nat, +h: Nat, +prev: Table, g: Graph) -> Table:
  match g:
    case Unused{}: EmptyTable{}
    case Vertex{n}: Leaf{evaluate(f, h, prev, n)}
    case Partition{l, r}:
      a b = sweep(f, h, prev, l) sweep(f, h, prev, r)
      Branch{a, b}

def layers(+plies: Nat, +h: Nat, +g: Graph) -> Table:
  match plies:
    case 0n: EmptyTable{}
    case 1n++f: sweep(f, h, layers(f, 1n+h, g), g)

def generate(+width: Nat, +plies: Nat, +h: Nat, +prefix: U32) -> Table:
  layers(plies, h, graph(width, 1, prefix))

def RowCorrect(+f: Nat, +h: Nat, entry: Entry) -> Data:
  match entry:
    case Row{k, v}: {v == V.at_depth(f, I.position(k, h)) : L.WDL}

def Valid(+f: Nat, +h: Nat, table: Table) -> Data:
  match table:
    case EmptyTable{}: Unit
    case Leaf{e}: RowCorrect(f, h, e)
    case Branch{l, r}: Sigma<&2, &2, Valid(f, h, l), _ => Valid(f, h, r)>

def Found(+f: Nat, +h: Nat, result: Maybe<&2, Entry>) -> Data:
  match result:
    case None{}: Unit
    case Some{e}: RowCorrect(f, h, e)

def selected(+f: Nat, +h: Nat, +high: Bool, +l: Table, +r: Table, +k: U32,
             left: Found(f, h, find(l, k)), right: Found(f, h, find(r, k))) ->
    Found(f, h, select_branch(high, u => find(l, k), u => find(r, k))):
  match high:
    case False{}: left
    case True{}: right

def found(+f: Nat, +h: Nat, +t: Table, +k: U32, valid: Valid(f, h, t)) -> Found(f, h, find(t, k)):
  match t:
    case EmptyTable{}: Unit{}
    case Leaf{e}: valid
    case Branch{+l, +r}:
      (left, right) = valid
      selected(f, h, I.bit(k, 1), l, r, U32.shr(k), found(f, h, l, U32.shr(k), left), found(f, h, r, U32.shr(k), right))

def resolved(+p: C.Position, +q: C.Position, +f: Nat, +v: L.WDL, +check: Maybe<&2, {p == q : C.Position}>,
             stored: {v == V.at_depth(f, q) : L.WDL}) -> {resolve(p, q, f, v, check) == V.at_depth(f, p) : L.WDL}:
  match check:
    case None{}: {==}
    case Some{eq}:
      %Equal.sym(C.Position, p, q, eq) : {v == V.at_depth(f, _) : L.WDL}
      stored

def read_correct(+f: Nat, +h: Nat, +p: C.Position, +entry: Maybe<&2, Entry>, ok: Found(f, h, entry)) ->
    {read(f, h, p, entry) == V.at_depth(f, p) : L.WDL}:
  match entry:
    case None{}: {==}
    case Some{Row{+k, +v}}:
      +q = I.position(k, h)
      resolved(p, q, f, v, I.same(p, q), ok)

def correct(+f: Nat, +h: Nat, +table: Table, +p: C.Position, valid: Valid(f, h, table)) ->
    {cached(f, h, table, p) == V.at_depth(f, p) : L.WDL}:
  read_correct(f, h, p, find(table, I.key(p)), found(f, h, table, I.key(p), valid))

def position_clock(+k: U32, +h: Nat) -> {C.clock(I.position(k, h)) == h : Nat}:
  match k:
    case U32{bits}: {==}

def horizon_correct(+h: Nat, +k: U32, +below: Bool, same: {Nat.is_lt(h, 100n) == below : Bool}) ->
    {horizon(h, k, below) == V.terminal(I.position(k, h)) : L.WDL}:
  match below:
    case True{}: {==}
    case False{}:
      +p = I.position(k, h)
      %Equal.sym(Nat, C.clock(p), h, position_clock(k, h)) : {L.Draw{} == V.terminal_value(Nat.is_lt(_, 100n), L.in_check(p) && L.no_moves(V.moves(p))) : L.WDL}
      %Equal.sym(Bool, Nat.is_lt(h, 100n), False{}, same) : {L.Draw{} == V.terminal_value(_, L.in_check(p) && L.no_moves(V.moves(p))) : L.WDL}
      {==}

def missing_correct(+f: Nat, +h: Nat, +k: U32) ->
    {missing(f, h, k) == V.at_depth(f, I.position(k, h)) : L.WDL}:
  match f:
    case 0n: horizon_correct(h, k, Nat.is_lt(h, 100n), {==})
    case 1n+n: {==}

def hit_correct(+f: Nat, +h: Nat, +k: U32, +stored: U32, +v: L.WDL, +same: Bool,
                eq: {U32.is_eq(k, stored) == same : Bool}, ok: {v == V.at_depth(f, I.position(stored, h)) : L.WDL}) ->
    {key_hit(f, h, k, v, same) == V.at_depth(f, I.position(k, h)) : L.WDL}:
  match same:
    case False{}: missing_correct(f, h, k)
    case True{}:
      %Equal.sym(U32, k, stored, Move.eq_u32(k, stored, eq)) : {v == V.at_depth(f, I.position(_, h)) : L.WDL}
      ok

def key_correct(+f: Nat, +h: Nat, +k: U32, +row: Maybe<&2, Entry>, ok: Found(f, h, row)) ->
    {key_read(f, h, k, row) == V.at_depth(f, I.position(k, h)) : L.WDL}:
  match row:
    case None{}: missing_correct(f, h, k)
    case Some{Row{+stored, +v}}: hit_correct(f, h, k, stored, v, U32.is_eq(k, stored), {==}, ok)

def edge_correct(+f: Nat, +h: Nat, +t: Table, +e: D.Edge, valid: Valid(f, 1n+h, t)) ->
    {edge_value(f, h, t, e) == D.meaning(f, h, e) : L.WDL}:
  match e:
    case D.Fixed{v}: {==}
    case D.Other{q, zero}: {==}
    case D.Indexed{+k}: key_correct(f, 1n+h, k, find(t, k), found(f, 1n+h, t, k, valid))

def edges_correct(+f: Nat, +h: Nat, +t: Table, +xs: E.Rows, +acc: L.WDL, +valid: Valid(f, 1n+h, t)) ->
    {best_edges(f, h, t, D.edges(xs), acc) == V.fold(f, G.rows(h, xs), acc) : L.WDL}:
  match xs:
    case Nil{}: Equal.sym(L.WDL, V.fold(f, [], acc), acc, V.fold_empty(f, acc))
    case +r <> +rest:
      +e = D.edge(r)
      +row = G.advance(h, r)
      +v = V.at_depth(f, L.child(row))
      eq = Equal.trans(L.WDL, edge_value(f, h, t, e), D.meaning(f, h, e), v, edge_correct(f, h, t, e, valid), D.edge_correct(f, h, r))
      %Equal.sym(L.WDL, V.fold(f, row <> G.rows(h, rest), acc), V.fold(f, G.rows(h, rest), L.better(acc, L.flip(v))),
                 V.fold_step(f, row, G.rows(h, rest), acc)) :
        {best_edges(f, h, t, D.edges(xs), acc) == _ : L.WDL}
      %Equal.sym(L.WDL, edge_value(f, h, t, e), v, eq) :
        {best_edges(f, h, t, D.edges(rest), L.better(acc, L.flip(_))) == V.fold(f, G.rows(h, rest), L.better(acc, L.flip(v))) : L.WDL}
      edges_correct(f, h, t, rest, L.better(acc, L.flip(v)), valid)

def select_correct(+on: Bool, +below: Bool, +mate: Bool, +p: C.Position, +a: L.WDL, +b: L.WDL,
                   term: {V.terminal_value(below, mate) == V.terminal(p) : L.WDL}, steps: {a == b : L.WDL}) ->
    {select_score(on, below, mate, u => a) == V.select(on, p, u => b) : L.WDL}:
  match on:
    case False{}: term
    case True{}: steps

def terminal_clock(+p: C.Position, +h: Nat, +empty: Bool, same: {empty == L.no_moves(V.moves(G.clocked(p, h))) : Bool}) ->
    {V.terminal_value(Nat.is_lt(h, 100n), L.in_check(p) && empty) == V.terminal(G.clocked(p, h)) : L.WDL}:
  +q = G.clocked(p, h)
  %G.time(p, h) : {V.terminal_value(Nat.is_lt(_, 100n), L.in_check(p) && empty) == V.terminal(q) : L.WDL}
  %G.check_clock(p, h) : {V.terminal_value(Nat.is_lt(C.clock(q), 100n), _ && empty) == V.terminal(q) : L.WDL}
  %same : {V.terminal_value(Nat.is_lt(C.clock(q), 100n), L.in_check(q) && empty) ==
            V.terminal_value(Nat.is_lt(C.clock(q), 100n), L.in_check(q) && _) : L.WDL}
  {==}

def live_clock(+p: C.Position, +h: Nat, +empty: Bool, same: {empty == L.no_moves(V.moves(G.clocked(p, h))) : Bool}) ->
    {M.active(p) && Bool.not(empty) == V.live(G.clocked(p, h)) : Bool}:
  %D.active_clock(p, h) : {_ && Bool.not(empty) == V.live(G.clocked(p, h)) : Bool}
  %same : {M.active(G.clocked(p, h)) && Bool.not(empty) == M.active(G.clocked(p, h)) && Bool.not(_) : Bool}
  {==}

def evaluate_correct(+f: Nat, +h: Nat, +t: Table, +p: C.Position, +xs: E.Rows,
                     +moves: {G.rows(h, xs) == V.moves(G.clocked(p, h)) : E.Rows}, valid: Valid(f, 1n+h, t)) ->
    {select_score(M.active(p) && Bool.not(L.no_moves(xs)), Nat.is_lt(h, 100n), L.in_check(p) && L.no_moves(xs),
                  u => best_edges(f, h, t, D.edges(xs), L.Loss{})) == V.at_depth(1n+f, G.clocked(p, h)) : L.WDL}:
  +q = G.clocked(p, h)
  +empty = L.no_moves(xs)
  +on = M.active(p) && Bool.not(empty)
  +mate = L.in_check(p) && empty
  +v = best_edges(f, h, t, D.edges(xs), L.Loss{})
  +empty_eq = Equal.trans(Bool, empty, L.no_moves(G.rows(h, xs)), L.no_moves(V.moves(q)),
    Equal.sym(Bool, L.no_moves(G.rows(h, xs)), empty, G.empty_rows(h, xs)), Equal.cong(E.Rows, Bool, L.no_moves, G.rows(h, xs), V.moves(q), moves))
  %live_clock(p, h, empty, empty_eq) :
    {select_score(on, Nat.is_lt(h, 100n), mate, u => v) == V.select(_, q, u => V.fold(f, V.moves(q), L.Loss{})) : L.WDL}
  steps = Equal.trans(L.WDL, v, V.fold(f, G.rows(h, xs), L.Loss{}), V.fold(f, V.moves(q), L.Loss{}),
    edges_correct(f, h, t, xs, L.Loss{}, valid), Equal.cong(E.Rows, L.WDL, ms => V.fold(f, ms, L.Loss{}), G.rows(h, xs), V.moves(q), moves))
  select_correct(on, Nat.is_lt(h, 100n), mate, q, v, V.fold(f, V.moves(q), L.Loss{}), terminal_clock(p, h, empty, empty_eq), steps)

def vertex_correct(+k: U32, +f: Nat, +h: Nat, +t: Table, valid: Valid(f, 1n+h, t)) ->
    RowCorrect(1n+f, h, evaluate(f, h, t, describe(k, I.position(k, 0n), V.moves(I.position(k, 0n))))):
  +p = I.position(k, 0n)
  %D.at_key(k, h) : {select_score(M.active(p) && Bool.not(L.no_moves(V.moves(p))), Nat.is_lt(h, 100n), L.in_check(p) && L.no_moves(V.moves(p)),
                        u => best_edges(f, h, t, D.edges(V.moves(p)), L.Loss{})) == V.at_depth(1n+f, _) : L.WDL}
  evaluate_correct(f, h, t, p, V.moves(p), G.fast_moves(p, h, 64n), valid)

def used_correct(+k: U32, +used: Bool, +f: Nat, +h: Nat, +prev: Table, valid: Valid(f, 1n+h, prev)) ->
    Valid(1n+f, h, sweep(f, h, prev, vertex(k, used))):
  match used:
    case False{}: Unit{}
    case True{}: vertex_correct(k, f, h, prev, valid)

def sweep_from(+depth: Nat, +bit: U32, +prefix: U32, +done: Bool, +f: Nat, +h: Nat, +prev: Table, +valid: Valid(f, 1n+h, prev)) ->
    Valid(1n+f, h, sweep(f, h, prev, graph_from(depth, bit, prefix, done))):
  match depth done:
    case 0n _: used_correct(prefix, distinct(prefix), f, h, prev, valid)
    case 1n+_ True{}: used_correct(prefix, distinct(prefix), f, h, prev, valid)
    case 1n++n False{}:
      +next = U32.shl(bit)
      +right = U32.or(prefix, bit)
      (sweep_from(n, next, prefix, ordinary_leaf(n, next, prefix), f, h, prev, valid),
       sweep_from(n, next, right, ordinary_leaf(n, next, right), f, h, prev, valid))

def iterated(+depth: Nat, +bit: U32, +prefix: U32, +plies: Nat, +h: Nat) ->
    Valid(plies, h, layers(plies, h, graph(depth, bit, prefix))):
  match plies:
    case 0n: Unit{}
    case 1n++f: sweep_from(depth, bit, prefix, ordinary_leaf(depth, bit, prefix), f, h, layers(f, 1n+h, graph(depth, bit, prefix)), iterated(depth, bit, prefix, f, 1n+h))

def generated(+width: Nat, +plies: Nat, +h: Nat, +prefix: U32) -> Valid(plies, h, generate(width, plies, h, prefix)):
  iterated(width, 1, prefix, plies, h)
