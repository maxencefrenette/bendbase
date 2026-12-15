import Base
import ../laws/laws.bend as L
import ./three_man_value.bend as V
import ../laws/move_rules.bend as C
import ./three_man_index.bend as I
import ./three_man_material.bend as M
import ./three_man_move.bend as Move
import ./three_man_edges.bend as D
import ./three_man_graph.bend as G
import ./sparse_board.bend as B
import ./fixed_board.bend as Fixed
import ./fixed_target.bend as Check
import ./sparse_index.bend as X
import ./sparse_moves.bend as S

# Keep the same keys as the three-man directory. A capture or an unusual
# successor can still take the reference path without materializing the
# other boards.
def target(+k: U32) -> Fixed.Target:
  t = Fixed.fill(U32.and(k, 63), U32.and(U32.shrn(k, 6n), 63), U32.and(U32.shrn(k, 12n), 63), I.bit(k, 262144), I.decode(I.piece_code(k)))
  Fixed.Target{t, I.bit(k, 524288), I.rights(k), 64}

def position(k: U32) -> S.Position: S.sparse(target(k))

def decoded(+k: U32) -> {S.expand(position(k)) == I.position(k, 0n) : C.Position}:
  match k:
    case U32{+bits}:
      %Fixed.fill_exact(U32.and(k, 63), U32.and(U32.shrn(k, 6n), 63), U32.and(U32.shrn(k, 12n), 63), I.bit(k, 262144), I.decode(I.piece_code(k))) :
        {S.expand(position(k)) == C.Pos{_, I.bit(k, 524288), I.rights(k), 64, 0n} : C.Position}
      {==}

def flags(white: Bool, rights: U32) -> U32:
  U32.or(C.choose(white, 524288, 0), U32.shln(U32.and(rights, 15), 20n))

def key(p: S.Position) -> U32:
  match p:
    case S.Pos{b, w, r, _, _}: U32.or(X.squares(b, 0), flags(w, r))

def key_exact(+p: S.Position) -> {key(p) == I.key(S.expand(p)) : U32}:
  match p:
    case S.Pos{+b, +w, +r, _, _}:
      Equal.cong(U32, U32, x => U32.or(x, flags(w, r)), X.squares(b, 0), I.squares(B.expand(b), 0), X.squares_exact(b, 0))

def contains(b: B.Board, found: Bool) -> Bool:
  match b found:
    case _ True{}: True{}
    case B.End{_} False{}: False{}
    case B.Occupied{_, w, k, t} False{}: contains(t, M.extra(C.Man{w, k}))

def empty_run(+n: Nat, +t: C.Board) -> {M.has_extra(B.blanks(n, t)) == M.has_extra(t) : Bool}:
  match n:
    case 0n: {==}
    case 1n++j: empty_run(j, t)

def has_exact(+b: B.Board, +found: Bool) -> {contains(b, found) == found || M.has_extra(B.expand(b)) : Bool}:
  match b found:
    case _ True{}: {==}
    case B.End{+n} False{}: Equal.sym(Bool, M.has_extra(B.expand(b)), False{}, empty_run(n, []))
    case B.Occupied{+n, +w, +k, +t} False{}:
      %Equal.sym(Bool, M.has_extra(B.expand(b)), M.has_extra(C.Man{w, k} <> B.expand(t)), empty_run(n, C.Man{w, k} <> B.expand(t))) :
        {contains(b, False{}) == _ : Bool}
      has_exact(t, M.extra(C.Man{w, k}))

def active(p: S.Position) -> Bool:
  match p:
    case S.Pos{b, _, _, _, _}: contains(b, False{})

def active_exact(+p: S.Position) -> {active(p) == Move.active(S.expand(p)) : Bool}:
  match p:
    case S.Pos{+b, _, _, _, _}: has_exact(b, False{})

def child_key(p: S.Child) -> U32:
  match p:
    case S.Child{b, w, r, _, _}: U32.or(X.mobile(b), flags(w, r))

def child_exact(+p: S.Child) -> {child_key(p) == key(S.position(p)) : U32}:
  match p:
    case S.Child{+b, +w, +r, _, _}:
      %X.mobile_exact(b) : {child_key(p) == U32.or(_, flags(w, r)) : U32}
      {==}

def board(p: S.Position) -> C.Position:
  match p:
    case S.Pos{b, w, r, ep, h}: C.Pos{B.materialize(b), w, r, ep, h}

def board_exact(+p: S.Position) -> {board(p) == S.expand(p) : C.Position}:
  match p:
    case S.Pos{+b, +w, +r, +ep, +h}:
      %B.materialized(b) : {board(p) == C.Pos{_, w, r, ep, h} : C.Position}
      {==}

def terminal(check: Bool, p: S.Position) -> L.WDL:
  match check:
    case False{}: L.Draw{}
    case True{}: V.terminal_value(True{}, S.no_moves(S.moves(p)))

def terminal_exact(+check: Bool, +b: B.Board, +w: Bool, +r: U32, +ep: U32) ->
    {terminal(check, S.Pos{b, w, r, ep, 0n}) == D.terminal(check, S.expand(S.Pos{b, w, r, ep, 0n})) : L.WDL}:
  match check:
    case False{}: {==}
    case True{}:
      +p = {S.Pos{b, w, r, ep, 0n} : S.Position}
      %S.exact(p) : {terminal(True{}, p) == V.terminal_value(True{}, L.no_moves(_)) : L.WDL}
      %S.empty_exact(S.moves(p)) : {terminal(True{}, p) == V.terminal_value(True{}, _) : L.WDL}
      {==}

# Only a checked king can be mated after capturing the last officer.
def capture(+p: S.Position, live: Bool) -> D.Edge:
  match p live:
    case _ True{}: D.Other{board(p), True{}}
    case S.Pos{b, w, r, ep, _} False{}: D.Fixed{terminal(S.checked(p), S.Pos{b, w, r, ep, 0n})}

def captured(+p: S.Position, +live: Bool) ->
    {capture(p, live) == D.capture(S.expand(p), live) : D.Edge}:
  match p live:
    case _ True{}:
      %board_exact(p) : {capture(p, True{}) == D.Other{_, True{}} : D.Edge}
      {==}
    case S.Pos{+b, +w, +r, +ep, _} False{}:
      +q = {S.Pos{b, w, r, ep, 0n} : S.Position}
      %S.checked_exact(p) : {capture(p, False{}) == D.Fixed{D.terminal(_, S.expand(q))} : D.Edge}
      Equal.cong(L.WDL, D.Edge, v => D.Fixed{v}, terminal(S.checked(p), q), D.terminal(S.checked(p), S.expand(q)),
        terminal_exact(S.checked(p), b, w, r, ep))

def quiet(q: S.Child, k: U32, yes: Bool) -> D.Edge:
  match yes:
    case True{}: D.Indexed{k}
    case False{}: D.Other{board(S.position(q)), False{}}

def quiet_exact(+q: S.Child, +k: U32, +yes: Bool) -> {quiet(q, k, yes) == D.quiet(S.expand(S.position(q)), k, yes) : D.Edge}:
  match yes:
    case True{}: {==}
    case False{}:
      %board_exact(S.position(q)) : {quiet(q, k, False{}) == D.Other{_, False{}} : D.Edge}
      {==}

def edge(r: S.Row) -> D.Edge:
  match r:
    case S.Played{_, q, True{}}:
      +p = S.position(q)
      capture(p, active(p))
    case S.Played{_, +q, False{}}:
      +k = child_key(q)
      quiet(q, k, Check.equal(q, target(k)))

def edge_exact(+r: S.Row) -> {edge(r) == D.edge(S.result(r)) : D.Edge}:
  match r:
    case S.Played{_, +q, True{}}:
      +p = S.position(q)
      +v = S.expand(p)
      %Equal.sym(Bool, Move.active(G.clocked(v, 0n)), Move.active(v), D.active_clock(v, 0n)) :
        {edge(r) == D.capture(v, _) : D.Edge}
      %active_exact(p) : {edge(r) == D.capture(v, _) : D.Edge}
      captured(p, active(p))
    case S.Played{_, +q, False{}}:
      +v = S.position(q)
      +p = S.expand(v)
      +k = child_key(q)
      %Equal.trans(U32, k, key(v), I.key(p), child_exact(q), key_exact(v)) :
        {edge(r) == D.quiet(p, _, I.same_position(G.clocked(p, 0n), I.position(_, 0n))) : D.Edge}
      %decoded(k) : {edge(r) == D.quiet(p, k, I.same_position(G.clocked(p, 0n), _)) : D.Edge}
      %X.equal_exact(v, position(k)) : {edge(r) == D.quiet(p, k, _) : D.Edge}
      %Check.equal_exact(q, target(k)) : {edge(r) == D.quiet(p, k, _) : D.Edge}
      quiet_exact(q, k, Check.equal(q, target(k)))

def Edges() -> Data: List<&2, D.Edge>
def emit(u: Unit, r: S.Row, t: Edges) -> Edges: edge(r) <> t

def edges(xs: S.Rows) -> Edges: S.fold(~Unit, ~Edges, ~emit, Unit{}, xs, [])

def empty(xs: Edges) -> Bool:
  match xs:
    case Nil{}: True{}
    case _ <> _: False{}

def empty_exact(+xs: S.Rows) -> {empty(edges(xs)) == S.no_moves(xs) : Bool}:
  match xs:
    case Nil{}: {==}
    case _ <> _: {==}

def exact(+xs: S.Rows) -> {edges(xs) == D.edges(S.dense(xs)) : List<&2, D.Edge>}:
  match xs:
    case Nil{}: {==}
    case +r <> +tail:
      %edge_exact(r) : {edges(xs) == _ <> D.edges(S.dense(tail)) : List<&2, D.Edge>}
      Equal.cong(List<&2, D.Edge>, List<&2, D.Edge>, t => edge(r) <> t, edges(tail), D.edges(S.dense(tail)), exact(tail))
