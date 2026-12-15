import Base
import ./previous_mover.bend as PreviousMover
import ./move_targets.bend as Targets
import ./three_man_sparse.bend as Sparse
import ./sparse_moves.bend as S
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
import ./clock_profile.bend as P
import ./profile_table.bend as Q
import ./retrograde.bend as R
import ./retrograde_masks.bend as Masks
import ./king_safety.bend as K

type Entry is Data:
  Row{key: U32, result: L.WDL}

type Table is Data:
  EmptyTable{}
  Leaf{entry: Entry}
  Branch{left: Table, right: Table}

# Bits are consumed from least to most significant, in the same order
# used to generate the two halves. An empty table represents depth zero.
def find_bit(table: Table, +k: U32, high: Bool) -> Maybe<&2, Entry>:
  match table high:
    case EmptyTable{} _: None{}
    case Leaf{entry} _: Some{entry}
    case Branch{left, _} False{}:
      +next = U32.shr(k)
      find_bit(left, next, I.bit(next, 1))
    case Branch{_, right} True{}:
      +next = U32.shr(k)
      find_bit(right, next, I.bit(next, 1))

def find(table: Table, +k: U32) -> Maybe<&2, Entry>:
  find_bit(table, k, I.bit(k, 1))

def resolve(+p: C.Position, f: Nat, v: L.WDL, match_key: Bool) -> L.WDL:
  match match_key:
    case False{}: V.at_depth(f, p)
    case True{}: v

def read(+f: Nat, +h: Nat, +p: C.Position, row: Maybe<&2, Entry>) -> L.WDL:
  match row:
    case None{}: V.at_depth(f, p)
    case Some{Row{+k, v}}:
      +q = I.position(k, h)
      resolve(p, f, v, I.same_position(p, q))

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
  Position{k, M.active(p) && Bool.not(empty), Fast.mate(empty, p), D.edges(xs)}

def possible_rights(k: U32, rights: U32) -> Bool:
  match rights:
    case 0: True{}
    case +r: U32.is_eq(r, I.rook_right(k))

def distinct(+k: U32) -> Bool:
  +white = U32.and(k, 63)
  +black = U32.and(U32.shrn(k, 6n), 63)
  +extra = U32.and(U32.shrn(k, 12n), 63)
  U32.is_ne(white, black) && U32.is_ne(white, extra) && U32.is_ne(black, extra) && possible_rights(k, I.rights(k))

# No legal predecessor can point at a key where the player who just
# moved left their king in check. Invalid placements are still skipped
# before decoding, as are castling flags without the corresponding rook.
def possible(k: U32, on: Bool) -> Bool:
  match on:
    case False{}: False{}
    case True{}: PreviousMover.sparse(Sparse.position(k))

def used(+k: U32) -> Bool: possible(k, distinct(k))

def kept(+k: U32, +on: Bool, ok: {L.admissible(I.position(k, 0n)) == True{} : Bool}) ->
    {possible(k, on) == on : Bool}:
  match on:
    case False{}: {==}
    case True{}:
      +p = Sparse.position(k)
      %Equal.sym(Bool, PreviousMover.sparse(p), PreviousMover.safe(S.expand(p)), PreviousMover.sparse_exact(p)) :
        {_ == True{} : Bool}
      %Equal.sym(C.Position, S.expand(p), I.position(k, 0n), Sparse.decoded(k)) :
        {PreviousMover.safe(_) == True{} : Bool}
      PreviousMover.required(I.position(k, 0n), ok)

def compact(k: U32, +p: S.Position, +xs: Sparse.Edges) -> Node:
  +empty = Sparse.empty(xs)
  Position{k, Sparse.active(p) && Bool.not(empty), S.mate(empty, p), xs}

def compact_exact(+k: U32, +p: S.Position, +xs: S.Rows) -> {compact(k, p, Sparse.edges(xs)) == describe(k, S.expand(p), S.dense(xs)) : Node}:
  +empty = S.no_moves(xs)
  %Equal.sym(Bool, Sparse.empty(Sparse.edges(xs)), empty, Sparse.empty_exact(xs)) :
    {Position{k, Sparse.active(p) && Bool.not(_), S.mate(_, p), Sparse.edges(xs)} == describe(k, S.expand(p), S.dense(xs)) : Node}
  %S.empty_exact(xs) : {Position{k, Sparse.active(p) && Bool.not(empty), S.mate(empty, p), Sparse.edges(xs)} == Position{k, M.active(S.expand(p)) && Bool.not(_), Fast.mate(_, S.expand(p)), D.edges(S.dense(xs))} : Node}
  %Sparse.active_exact(p) : {Position{k, Sparse.active(p) && Bool.not(empty), S.mate(empty, p), Sparse.edges(xs)} == Position{k, _ && Bool.not(empty), Fast.mate(empty, S.expand(p)), D.edges(S.dense(xs))} : Node}
  %S.mate_exact(empty, p) : {Position{k, Sparse.active(p) && Bool.not(empty), S.mate(empty, p), Sparse.edges(xs)} == Position{k, Sparse.active(p) && Bool.not(empty), _, D.edges(S.dense(xs))} : Node}
  %Sparse.exact(xs) : {Position{k, Sparse.active(p) && Bool.not(empty), S.mate(empty, p), Sparse.edges(xs)} == Position{k, Sparse.active(p) && Bool.not(empty), S.mate(empty, p), _} : Node}
  {==}

def position(book: Targets.Table, +k: U32) -> Node:
  +p = Sparse.position(k)
  compact(k, p, S.load(~Unit, ~Sparse.Edges, ~Sparse.emit, Unit{}, book, p, []))

def described(+d: Nat, +k: U32) -> {position(Targets.table(d), k) == describe(k, I.position(k, 0n), Fast.all_moves(I.position(k, 0n))) : Node}:
  +p = Sparse.position(k)
  %Sparse.decoded(k) : {position(Targets.table(d), k) == describe(k, _, Fast.all_moves(_)) : Node}
  %S.rows_exact(p) : {position(Targets.table(d), k) == describe(k, S.expand(p), _) : Node}
  %Equal.sym(Sparse.Edges, S.load(~Unit, ~Sparse.Edges, ~Sparse.emit, Unit{}, Targets.table(d), p, []), Sparse.edges(S.rows(p)),
    S.loaded(~Unit, ~Sparse.Edges, ~Sparse.emit, Unit{}, Targets.table(d), p, [], Targets.valid(d))) :
    {compact(k, p, _) == describe(k, S.expand(p), S.dense(S.rows(p))) : Node}
  compact_exact(k, p, S.rows(p))

def vertex(book: Targets.Table, +k: U32, used: Bool) -> Graph:
  match used:
    case False{}: Unused{}
    case True{}: Vertex{position(book, k)}

# Once all twenty placement bits are set, an ordinary leaf suffices if
# neither player can retain a right. The stored full key guards every read.
def ordinary_leaf(depth: Nat, bit: U32, prefix: U32) -> Bool:
  match depth bit:
    case 1n+_ 1048576: U32.is_eq(I.rook_right(prefix), 0)
    case _ _: False{}

def graph_from(+book: Targets.Table, depth: Nat, +bit: U32, +prefix: U32, done: Bool) -> Graph:
  match depth done:
    case 0n _: vertex(book, prefix, used(prefix))
    case 1n+_ True{}: vertex(book, prefix, used(prefix))
    case 1n++n False{}:
      +next = U32.shl(bit)
      +right = U32.or(prefix, bit)
      a b = graph_from(book, n, next, prefix, ordinary_leaf(n, next, prefix)) graph_from(book, n, next, right, ordinary_leaf(n, next, right))
      Partition{a, b}

def graph(+depth: Nat, +bit: U32, +prefix: U32) -> Graph:
  graph_from(Targets.table(Nat.min(depth, 6n)), depth, bit, prefix, ordinary_leaf(depth, bit, prefix))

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

def found_bit(+f: Nat, +h: Nat, +t: Table, +k: U32, +high: Bool, valid: Valid(f, h, t)) -> Found(f, h, find_bit(t, k, high)):
  match t high:
    case EmptyTable{} _: Unit{}
    case Leaf{e} _: valid
    case Branch{+l, r} False{}:
      (left, _) = valid
      +next = U32.shr(k)
      found_bit(f, h, l, next, I.bit(next, 1), left)
    case Branch{l, +r} True{}:
      (_, right) = valid
      +next = U32.shr(k)
      found_bit(f, h, r, next, I.bit(next, 1), right)

def found(+f: Nat, +h: Nat, +t: Table, +k: U32, valid: Valid(f, h, t)) -> Found(f, h, find(t, k)):
  found_bit(f, h, t, k, I.bit(k, 1), valid)

def resolved(+p: C.Position, +q: C.Position, +f: Nat, +v: L.WDL, +check: Bool, ok: {I.same_position(p, q) == check : Bool},
             stored: {v == V.at_depth(f, q) : L.WDL}) -> {resolve(p, f, v, check) == V.at_depth(f, p) : L.WDL}:
  match check:
    case False{}: {==}
    case True{}:
      %Equal.sym(C.Position, p, q, I.positions_agree(p, q, ok)) : {v == V.at_depth(f, _) : L.WDL}
      stored

def read_correct(+f: Nat, +h: Nat, +p: C.Position, +entry: Maybe<&2, Entry>, ok: Found(f, h, entry)) ->
    {read(f, h, p, entry) == V.at_depth(f, p) : L.WDL}:
  match entry:
    case None{}: {==}
    case Some{Row{+k, +v}}:
      +q = I.position(k, h)
      resolved(p, q, f, v, I.same_position(p, q), {==}, ok)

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
  +empty = L.no_moves(V.moves(p))
  %Equal.sym(Bool, Fast.mate(empty, p), L.in_check(p) && empty, Fast.mate_exact(empty, p)) :
    {select_score(M.active(p) && Bool.not(empty), Nat.is_lt(h, 100n), _,
      u => best_edges(f, h, t, D.edges(V.moves(p)), L.Loss{})) == V.at_depth(1n+f, I.position(k, h)) : L.WDL}
  %D.at_key(k, h) : {select_score(M.active(p) && Bool.not(L.no_moves(V.moves(p))), Nat.is_lt(h, 100n), L.in_check(p) && L.no_moves(V.moves(p)),
                        u => best_edges(f, h, t, D.edges(V.moves(p)), L.Loss{})) == V.at_depth(1n+f, _) : L.WDL}
  evaluate_correct(f, h, t, p, V.moves(p), G.all_moves(p, h), valid)

def used_correct(+d: Nat, +k: U32, +used: Bool, +f: Nat, +h: Nat, +prev: Table, valid: Valid(f, 1n+h, prev)) ->
    Valid(1n+f, h, sweep(f, h, prev, vertex(Targets.table(d), k, used))):
  match used:
    case False{}: Unit{}
    case True{}:
      +p = I.position(k, 0n)
      %Equal.sym(Node, position(Targets.table(d), k), describe(k, p, Fast.all_moves(p)), described(d, k)) : RowCorrect(1n+f, h, evaluate(f, h, prev, _))
      vertex_correct(k, f, h, prev, valid)

def sweep_from(+d: Nat, +depth: Nat, +bit: U32, +prefix: U32, +done: Bool, +f: Nat, +h: Nat, +prev: Table, +valid: Valid(f, 1n+h, prev)) ->
    Valid(1n+f, h, sweep(f, h, prev, graph_from(Targets.table(d), depth, bit, prefix, done))):
  match depth done:
    case 0n _: used_correct(d, prefix, used(prefix), f, h, prev, valid)
    case 1n+_ True{}: used_correct(d, prefix, used(prefix), f, h, prev, valid)
    case 1n++n False{}:
      +next = U32.shl(bit)
      +right = U32.or(prefix, bit)
      (sweep_from(d, n, next, prefix, ordinary_leaf(n, next, prefix), f, h, prev, valid),
       sweep_from(d, n, next, right, ordinary_leaf(n, next, right), f, h, prev, valid))

def iterated(+depth: Nat, +bit: U32, +prefix: U32, +plies: Nat, +h: Nat) ->
    Valid(plies, h, layers(plies, h, graph(depth, bit, prefix))):
  match plies:
    case 0n: Unit{}
    case 1n++f: sweep_from(Nat.min(depth, 6n), depth, bit, prefix, ordinary_leaf(depth, bit, prefix), f, h, layers(f, 1n+h, graph(depth, bit, prefix)), iterated(depth, bit, prefix, f, 1n+h))

# The work queue proposes a clock profile for every stored position. Freeze its
# dense labels into the same trie order as probes, then check the move equations.
def reverse(g: Graph, w: Masks.Work) -> Masks.Work:
  match g:
    case Unused{}: w
    case Vertex{Position{k, on, mate, xs}}: R.vertex(k, on, mate, xs, w)
    case Partition{l, r}: reverse(r, reverse(l, w))

def leaf_profile(k: U32, fetched: Array<U32> & P.Profile) -> Array<U32> & Q.Table:
  (a, v) = fetched
  (a, Q.Leaf{Q.Row{k, v}})

def branch_profile(l: Q.Table, pair: Array<U32> & Q.Table) -> Array<U32> & Q.Table:
  (a, r) = pair
  (a, Q.Branch{l, r})

def with_left(pair: Array<U32> & Q.Table, rest: Array<U32> -> Q.Table -> Array<U32> & Q.Table) -> Array<U32> & Q.Table:
  (a, l) = pair
  rest(a, l)

def profiles(g: Graph, a: Array<U32>) -> Array<U32> & Q.Table:
  match g:
    case Unused{}: (a, Q.EmptyTable{})
    case Vertex{Position{+k, _, _, _}}: leaf_profile(k, R.get(a, k))
    case Partition{l, r}: with_left(profiles(l, a), b => t => branch_profile(t, profiles(r, b)))

def keep_profiles(pair: Array<U32> & Q.Table) -> Q.Table:
  (_, t) = pair
  t

def proposal(+g: Graph, width: Nat) -> Q.Table:
  w = reverse(g, Masks.start(Nat.min(1n+width, 21n)))
  # Include the boundary wave before checking all local clock equations.
  keep_profiles(profiles(g, Masks.solve(~Masks.grouped, 101n, 3, False{}, w)))

def certified(+all: Q.Table, g: Graph, t: Q.Table) -> Bool:
  match g t:
    case Unused{} Q.EmptyTable{}: True{}
    case Vertex{Position{+k, +on, +mate, +xs}} Q.Leaf{Q.Row{stored, v}}:
      (U32.is_eq(k, stored) && Q.closed(all, xs)) && Q.equal(v, Q.result(all, on, mate, xs))
    case Partition{l, r} Q.Branch{a, b}:
      x y = certified(all, l, a) certified(all, r, b)
      x && y
    case _ _: False{}

def project(+r: Nat, t: Q.Table) -> Table:
  match t:
    case Q.EmptyTable{}: EmptyTable{}
    case Q.Leaf{Q.Row{k, v}}: Leaf{Row{k, P.value(r, v)}}
    case Q.Branch{a, b}:
      l h = project(r, a) project(r, b)
      Branch{l, h}

def projected_row(r: Nat, e: Maybe<&2, Q.Entry>) -> Maybe<&2, Entry>:
  match e:
    case None{}: None{}
    case Some{Q.Row{k, p}}: Some{Row{k, P.value(r, p)}}

def find_project(+r: Nat, +t: Q.Table, +k: U32, +high: Bool) ->
    {find_bit(project(r, t), k, high) == projected_row(r, Q.find_bit(t, k, high)) : Maybe<&2, Entry>}:
  match t high:
    case Q.EmptyTable{} _: {==}
    case Q.Leaf{Q.Row{_, _}} _: {==}
    case Q.Branch{+l, _} False{}:
      +next = U32.shr(k)
      find_project(r, l, next, I.bit(next, 1))
    case Q.Branch{_, +b} True{}:
      +next = U32.shr(k)
      find_project(r, b, next, I.bit(next, 1))

def profile_hit(+f: Nat, +h: Nat, +k: U32, +e: Maybe<&2, Q.Entry>, yes: {Q.present(k, e) == True{} : Bool}) ->
    {L.flip(key_read(f, h, k, projected_row(f, e))) == P.value(1n+f, Q.child(e)) : L.WDL}:
  match e:
    case None{}: Empty.absurd({L.flip(missing(f, h, k)) == L.Draw{} : L.WDL}, Move.absurd_bool(yes))
    case Some{Q.Row{+s, +p}}:
      %Equal.sym(Bool, U32.is_eq(k, s), True{}, yes) :
        {L.flip(key_hit(f, h, k, P.value(f, p), _)) == P.value(1n+f, P.quiet(p)) : L.WDL}
      Equal.sym(L.WDL, P.value(1n+f, P.quiet(p)), L.flip(P.value(f, p)), P.waited(f, p))

def profile_edge(+f: Nat, +h: Nat, +t: Q.Table, +e: D.Edge, yes: {Q.known(t, e) == True{} : Bool}) ->
    {L.flip(edge_value(f, h, project(f, t), e)) == P.value(1n+f, Q.edge(t, e)) : L.WDL}:
  match e:
    case D.Fixed{+v}: Equal.sym(L.WDL, P.value(1n+f, P.reset(v)), L.flip(v), P.reset_value(f, v))
    case D.Indexed{+k}:
      %Equal.sym(Maybe<&2, Entry>, find(project(f, t), k), projected_row(f, Q.find(t, k)), find_project(f, t, k, I.bit(k, 1))) :
        {L.flip(key_read(f, 1n+h, k, _)) == P.value(1n+f, Q.child(Q.find(t, k))) : L.WDL}
      profile_hit(f, 1n+h, k, Q.find(t, k), yes)
    case D.Other{_, _}: Empty.absurd({L.flip(edge_value(f, h, project(f, t), e)) == P.value(1n+f, Q.edge(t, e)) : L.WDL}, Move.absurd_bool(yes))

def profile_best(+f: Nat, +h: Nat, +t: Q.Table, +xs: List<&2, D.Edge>, +acc: P.Profile, +yes: {Q.closed(t, xs) == True{} : Bool}) ->
    {best_edges(f, h, project(f, t), xs, P.value(1n+f, acc)) == P.value(1n+f, Q.best(t, xs, acc)) : L.WDL}:
  match xs:
    case Nil{}: {==}
    case +e <> +rest:
      +r = {1n+f : Nat}
      +v = L.flip(edge_value(f, h, project(f, t), e))
      +p = Q.edge(t, e)
      +next = P.better(acc, p)
      first = profile_edge(f, h, t, e, K.and_left(Q.known(t, e), Q.closed(t, rest), yes))
      step = Equal.trans(L.WDL, L.better(P.value(r, acc), v), L.better(P.value(r, acc), P.value(r, p)), P.value(r, next),
        Equal.cong(L.WDL, L.WDL, x => L.better(P.value(r, acc), x), v, P.value(r, p), first), P.best(r, acc, p))
      %Equal.sym(L.WDL, L.better(P.value(r, acc), v), P.value(r, next), step) :
        {best_edges(f, h, project(f, t), rest, _) == P.value(r, Q.best(t, rest, next)) : L.WDL}
      profile_best(f, h, t, rest, next, K.and_right(Q.known(t, e), Q.closed(t, rest), yes))

def profile_score(+f: Nat, +h: Nat, +t: Q.Table, +on: Bool, +mate: Bool, +xs: List<&2, D.Edge>,
                  below: {Nat.is_lt(h, 100n) == True{} : Bool}, yes: {Q.closed(t, xs) == True{} : Bool}) ->
    {select_score(on, Nat.is_lt(h, 100n), mate, u => best_edges(f, h, project(f, t), xs, L.Loss{})) == P.value(1n+f, Q.result(t, on, mate, xs)) : L.WDL}:
  match on mate:
    case True{} _: profile_best(f, h, t, xs, P.LossIn{0n}, yes)
    case False{} True{}:
      %Equal.sym(Bool, Nat.is_lt(h, 100n), True{}, below) : {V.terminal_value(_, True{}) == L.Loss{} : L.WDL}
      {==}
    case False{} False{}:
      %Equal.sym(Bool, Nat.is_lt(h, 100n), True{}, below) : {V.terminal_value(_, False{}) == L.Draw{} : L.WDL}
      {==}

def profile_vertex(+f: Nat, +h: Nat, +all: Q.Table, +k: U32, +on: Bool, +mate: Bool, +xs: List<&2, D.Edge>, +stored: U32, +p: P.Profile,
    below: {Nat.is_lt(h, 100n) == True{} : Bool},
    +yes: {(U32.is_eq(k, stored) && Q.closed(all, xs)) && Q.equal(p, Q.result(all, on, mate, xs)) == True{} : Bool}) ->
    {Leaf{evaluate(f, h, project(f, all), Position{k, on, mate, xs})} == Leaf{Row{stored, P.value(1n+f, p)}} : Table}:
  +score = Q.result(all, on, mate, xs)
  +a = U32.is_eq(k, stored)
  +b = Q.closed(all, xs)
  +c = Q.equal(p, score)
  +ab = K.and_left(a && b, c, yes)
  %Move.eq_u32(k, stored, K.and_left(a, b, ab)) :
    {Leaf{evaluate(f, h, project(f, all), Position{k, on, mate, xs})} == Leaf{Row{_, P.value(1n+f, p)}} : Table}
  %Equal.sym(P.Profile, p, score, Q.equal_sound(p, score, K.and_right(a && b, c, yes))) :
    {Leaf{evaluate(f, h, project(f, all), Position{k, on, mate, xs})} == Leaf{Row{k, P.value(1n+f, _)}} : Table}
  Equal.cong(L.WDL, Table, v => Leaf{Row{k, v}},
    select_score(on, Nat.is_lt(h, 100n), mate, u => best_edges(f, h, project(f, all), xs, L.Loss{})), P.value(1n+f, score),
    profile_score(f, h, all, on, mate, xs, below, K.and_right(a, b, ab)))

def profile_sweep(+f: Nat, +h: Nat, +all: Q.Table, +g: Graph, +t: Q.Table, +below: {Nat.is_lt(h, 100n) == True{} : Bool},
                  +yes: {certified(all, g, t) == True{} : Bool}) -> {sweep(f, h, project(f, all), g) == project(1n+f, t) : Table}:
  match g t:
    case Unused{} Q.EmptyTable{}: {==}
    case Vertex{Position{+k, +on, +mate, +xs}} Q.Leaf{Q.Row{+stored, +p}}: profile_vertex(f, h, all, k, on, mate, xs, stored, p, below, yes)
    case Partition{+l, +r} Q.Branch{+a, +b}:
      +left = certified(all, l, a)
      +right = certified(all, r, b)
      %profile_sweep(f, h, all, l, a, below, K.and_left(left, right, yes)) :
        {Branch{sweep(f, h, project(f, all), l), sweep(f, h, project(f, all), r)} == Branch{_, project(1n+f, b)} : Table}
      Equal.cong(Table, Table, x => Branch{sweep(f, h, project(f, all), l), x}, sweep(f, h, project(f, all), r), project(1n+f, b),
        profile_sweep(f, h, all, r, b, below, K.and_right(left, right, yes)))
    case Unused{} Q.Leaf{_}: Empty.absurd({sweep(f, h, project(f, all), g) == project(1n+f, t) : Table}, Move.absurd_bool(yes))
    case Unused{} Q.Branch{_, _}: Empty.absurd({sweep(f, h, project(f, all), g) == project(1n+f, t) : Table}, Move.absurd_bool(yes))
    case Vertex{_} Q.EmptyTable{}: Empty.absurd({sweep(f, h, project(f, all), g) == project(1n+f, t) : Table}, Move.absurd_bool(yes))
    case Vertex{_} Q.Branch{_, _}: Empty.absurd({sweep(f, h, project(f, all), g) == project(1n+f, t) : Table}, Move.absurd_bool(yes))
    case Partition{_, _} Q.EmptyTable{}: Empty.absurd({sweep(f, h, project(f, all), g) == project(1n+f, t) : Table}, Move.absurd_bool(yes))
    case Partition{_, _} Q.Leaf{_}: Empty.absurd({sweep(f, h, project(f, all), g) == project(1n+f, t) : Table}, Move.absurd_bool(yes))

# A profile certificate proves all clock layers at once. An open graph, such
# as a caller's truncated width, still uses the exact depth-limited solver.
def horizon_fits(n: Nat, +h: Nat) -> Bool:
  match n:
    case 0n: Bool.not(Nat.is_lt(h, 100n))
    case 1n+i: Nat.is_lt(h, 100n) && horizon_fits(i, 1n+h)

def cutoff_table(+h: Nat, +t: Q.Table, +past: {Nat.is_lt(h, 100n) == False{} : Bool}) -> Valid(0n, h, project(0n, t)):
  match t:
    case Q.EmptyTable{}: Unit{}
    case Q.Leaf{Q.Row{+k, +p}}:
      Equal.trans(L.WDL, P.value(0n, p), L.Draw{}, V.terminal(I.position(k, h)), P.zero(p), horizon_correct(h, k, False{}, past))
    case Q.Branch{+a, +b}: (cutoff_table(h, a, past), cutoff_table(h, b, past))

def profiles_valid(+n: Nat, +h: Nat, +width: Nat, +prefix: U32, +t: Q.Table,
                   +fits: {horizon_fits(n, h) == True{} : Bool}, +yes: {certified(t, graph(width, 1, prefix), t) == True{} : Bool}) ->
    Valid(n, h, project(n, t)):
  match n:
    case 0n: cutoff_table(h, t, K.not_true(Nat.is_lt(h, 100n), fits))
    case 1n++f:
      +below = Nat.is_lt(h, 100n)
      +later = horizon_fits(f, 1n+h)
      +g = graph(width, 1, prefix)
      %profile_sweep(f, h, t, g, t, K.and_left(below, later, fits), yes) : Valid(1n+f, h, _)
      sweep_from(Nat.min(width, 6n), width, 1, prefix, ordinary_leaf(width, 1, prefix), f, h, project(f, t), profiles_valid(f, 1n+h, width, prefix, t, K.and_right(below, later, fits), yes))

def checked(ok: Bool, n: Nat, h: Nat, g: Graph, t: Q.Table) -> Table:
  match ok:
    case False{}: layers(n, h, g)
    case True{}: project(n, t)

def build(complete: Bool, +width: Nat, +n: Nat, +h: Nat, +g: Graph) -> Table:
  match complete:
    case False{}: layers(n, h, g)
    case True{}:
      +t = proposal(g, width)
      checked(certified(t, g, t), n, h, g, t)

def generate(+width: Nat, +plies: Nat, +h: Nat, +prefix: U32) -> Table:
  match plies:
    case 0n: EmptyTable{}
    case 1n+_: build(Nat.is_ge(width, 20n) && horizon_fits(plies, h), width, plies, h, graph(width, 1, prefix))

def checked_valid(+ok: Bool, +width: Nat, +n: Nat, +h: Nat, +prefix: U32, +t: Q.Table,
                  fits: {horizon_fits(n, h) == True{} : Bool}, eq: {certified(t, graph(width, 1, prefix), t) == ok : Bool}) ->
    Valid(n, h, checked(ok, n, h, graph(width, 1, prefix), t)):
  match ok:
    case False{}: iterated(width, 1, prefix, n, h)
    case True{}: profiles_valid(n, h, width, prefix, t, fits, eq)

def built(+complete: Bool, +width: Nat, +n: Nat, +h: Nat, +prefix: U32,
          eq: {Nat.is_ge(width, 20n) && horizon_fits(n, h) == complete : Bool}) ->
    Valid(n, h, build(complete, width, n, h, graph(width, 1, prefix))):
  match complete:
    case False{}: iterated(width, 1, prefix, n, h)
    case True{}:
      +g = graph(width, 1, prefix)
      +t = proposal(g, width)
      checked_valid(certified(t, g, t), width, n, h, prefix, t, K.and_right(Nat.is_ge(width, 20n), horizon_fits(n, h), eq), {==})

def generated(+width: Nat, +plies: Nat, +h: Nat, +prefix: U32) -> Valid(plies, h, generate(width, plies, h, prefix)):
  match plies:
    case 0n: Unit{}
    case 1n+_: built(Nat.is_ge(width, 20n) && horizon_fits(plies, h), width, plies, h, prefix, {==})
