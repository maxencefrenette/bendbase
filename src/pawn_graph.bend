import Base
import ./pawn_index.bend as Pawn
import ./four_man_material.bend as M
import ./table_address.bend as Addr
import ../laws/laws.bend as L
import ../laws/move_rules.bend as C
import ./table_layout.bend as I
import ./pawn_cache.bend as B
import ./pawn_value.bend as V
import ./wdl_trie.bend as T
import ./four_man_graph.bend as D
import ./three_man_index.bend as Three
import ./three_man_graph.bend as G
import ./move_exact.bend as E

def quiet(+q: C.Position, +k: Addr.Key, on: Bool,
          eq: Bool, tail: D.Edges) -> D.Edges:
  D.quiet(q, k, on, eq, tail)

# A quiet move changes only a mobile square and the side to move.
# Canonical files with no rights already have these fields in the
# desired orientation. Keep the complete key calculation for other files.
type Route is Data:
  Local{raw: U32}
  General{}

def simple(+l: Pawn.Layout) -> Bool: Bool.not(Pawn.mirrored(l) || Pawn.wing(l))

def local(on: Bool, k: Addr.Key) -> Route:
  match on:
    case False{}: General{}
    case True{}: Local{Addr.low(k)}

def plan(+s: I.Layout, +k: Addr.Key) -> Route:
  match s:
    case I.Layout{False{}, I.FixedPawns{l}}: local(simple(l),k)
    case I.Layout{True{}, I.FixedPawns{Pawn.WithPiece{+x,+i,+y,M.Rook{}}}}:
      local(simple(Pawn.WithPiece{x,i,y,M.Rook{}}) && U32.is_eq(I.rights(s,k),0),k)
    case _: General{}

def hint(old: U32, m: C.Move) -> Addr.Key:
  match m:
    case C.Step{a,b,_}: Addr.small(U32.and(D.update(a,b,old),524287))

def route(r: Route, s: I.Layout, m: C.Move, p: C.Position) -> Addr.Key:
  match r:
    case Local{old}: hint(old,m)
    case General{}: I.key(s,p)

def edges(+w: Nat, +s: I.Layout, +path: Route, +cache: B.Stock, xs: E.Rows) -> D.Edges:
  match xs:
    case Nil{}: D.End{}
    case C.Played{_, +p, True{}} <> tail: D.Fixed{B.reset(cache, p), edges(w, s, path, cache, tail)}
    case C.Played{+m, +p, False{}} <> tail:
      +k = route(path,s,m,p)
      +a = T.address(w, Addr.one(), Addr.zero(), k)
      +decoded = I.position(s, a, 64, 0n)
      quiet(p, k, I.usable(s, a, decoded), Three.same_position(G.clocked(p, 0n), decoded), edges(w, s, path, cache, tail))

def fallback(+unused: Nat, +p: C.Position) -> L.WDL:
  V.value(p)

def evaluate(+h: Nat, +prev: T.Table, xs: D.Edges, acc: L.WDL) -> L.WDL:
  D.evaluate_with(~fallback, 0n, h, prev, xs, acc)

def same_time(+p: C.Position, +s: I.Layout, +k: Addr.Key, +h: Nat,
              same: {G.clocked(p, 0n) == I.position(s, k, 64, 0n) : C.Position}) ->
    {G.clocked(p, h) == I.position(s, k, 64, h) : C.Position}:
  %G.clock_twice(p, 0n, h) : {_ == I.position(s, k, 64, h) : C.Position}
  %Equal.sym(C.Position, G.clocked(p, 0n), I.position(s, k, 64, 0n), same) : {G.clocked(_, h) == I.position(s, k, 64, h) : C.Position}
  {==}

def quiet_value(+w: Nat, +s: I.Layout, +k: Addr.Key, +q: C.Position, +h: Nat, +prev: T.Table,
    valid: B.Valid(w, s, 64, 1n+h, prev), yes: {I.enabled(s, T.address(w, Addr.one(), Addr.zero(), k)) == True{} : Bool},
    same: {G.clocked(q, 0n) == I.position(s, T.address(w, Addr.one(), Addr.zero(), k), 64, 0n) : C.Position}) ->
    {T.read(prev, k) == V.value(G.clocked(q, 1n+h)) : L.WDL}:
  +a = T.address(w, Addr.one(), Addr.zero(), k)
  %Equal.sym(C.Position, G.clocked(q, 1n+h), I.position(s, a, 64, 1n+h), same_time(q, s, a, 1n+h, same)) : {T.read(prev, k) == V.value(_) : L.WDL}
  Equal.trans(L.WDL, T.read(prev, k), B.slot(s, 64, 1n+h, a), V.value(I.position(s, a, 64, 1n+h)),
    T.correct(B.slot(s, 64, 1n+h), w, Addr.one(), Addr.zero(), prev, k, valid), B.active(s, 64, 1n+h, a, yes))

def quiet_correct(+w: Nat, +s: I.Layout, +q: C.Position, +k: Addr.Key, +on: Bool,
    +eq: Bool, ok: {Three.same_position(G.clocked(q, 0n), I.position(s, T.address(w, Addr.one(), Addr.zero(), k), 64, 0n)) == eq : Bool},
    +tail: D.Edges, +acc: L.WDL, +h: Nat, +prev: T.Table,
    yes: {I.enabled(s, T.address(w, Addr.one(), Addr.zero(), k)) == on : Bool}, valid: B.Valid(w, s, 64, 1n+h, prev)) ->
    {evaluate(h, prev, quiet(q, k, on, eq, tail), acc) == evaluate(h, prev, tail, L.better(acc, L.flip(V.value(G.clocked(q, 1n+h))))) : L.WDL}:
  match on eq:
    case True{} True{}:
      e = Three.positions_agree(G.clocked(q, 0n), I.position(s, T.address(w, Addr.one(), Addr.zero(), k), 64, 0n), ok)
      %Equal.sym(L.WDL, evaluate(h, prev, D.prepend(k, tail), acc), evaluate(h, prev, tail, D.improve(prev, k, acc)), D.prepended_with(~fallback, 0n, h, prev, k, tail, acc)) :
        {_ == evaluate(h, prev, tail, L.better(acc, L.flip(V.value(G.clocked(q, 1n+h))))) : L.WDL}
      %Equal.sym(L.WDL, D.improve(prev, k, acc), L.better(acc, L.flip(T.read(prev, k))), D.improve_exact(prev, k, acc)) :
        {evaluate(h, prev, tail, _) == evaluate(h, prev, tail, L.better(acc, L.flip(V.value(G.clocked(q, 1n+h))))) : L.WDL}
      Equal.cong(L.WDL, L.WDL, v => evaluate(h, prev, tail, L.better(acc, L.flip(v))), T.read(prev, k), V.value(G.clocked(q, 1n+h)),
        quiet_value(w, s, k, q, h, prev, valid, yes, e))
    case True{} False{}: {==}
    case False{} _: {==}

def edge_step(+w: Nat, +s: I.Layout, +path: Route, +cache: B.Stock, +r: C.MoveResult, +xs: E.Rows, +acc: L.WDL, +h: Nat, +prev: T.Table,
              valid: B.Valid(w, s, 64, 1n+h, prev), good: B.Sound(cache)) ->
    {evaluate(h, prev, edges(w, s, path, cache, r <> xs), acc) == evaluate(h, prev, edges(w, s, path, cache, xs),
      L.better(acc, L.flip(V.value(L.child(G.advance(h, r)))))) : L.WDL}:
  match r:
    case C.Played{_, +q, True{}}:
      Equal.cong(L.WDL, L.WDL, v => evaluate(h, prev, edges(w, s, path, cache, xs), L.better(acc, L.flip(v))),
        B.reset(cache, q), V.value(G.clocked(q, 0n)), B.reset_correct(cache, q, good))
    case C.Played{+m, +q, False{}}:
      +k = route(path,s,m,q)
      +a = T.address(w, Addr.one(), Addr.zero(), k)
      quiet_correct(w, s, q, k, I.enabled(s, a), Three.same_position(G.clocked(q, 0n), I.position(s, a, 64, 0n)), {==},
        edges(w, s, path, cache, xs), acc, h, prev, {==}, valid)

def best(xs: E.Rows, acc: L.WDL) -> L.WDL:
  List.foldl(~&2, ~C.MoveResult, ~L.WDL, ~v => m => L.better(v, L.flip(V.value(L.child(m)))), xs, acc)

def correct(+w: Nat, +s: I.Layout, +path: Route, +cache: B.Stock, +xs: E.Rows, +acc: L.WDL, +h: Nat, +prev: T.Table,
            +valid: B.Valid(w, s, 64, 1n+h, prev), +good: B.Sound(cache)) ->
    {evaluate(h, prev, edges(w, s, path, cache, xs), acc) == best(G.rows(h, xs), acc) : L.WDL}:
  match xs:
    case Nil{}: {==}
    case +r <> +rest:
      +next = L.better(acc, L.flip(V.value(L.child(G.advance(h, r)))))
      Equal.trans(L.WDL, evaluate(h, prev, edges(w, s, path, cache, r <> rest), acc), evaluate(h, prev, edges(w, s, path, cache, rest), next),
        best(G.rows(h, rest), next), edge_step(w, s, path, cache, r, rest, acc, h, prev, valid, good), correct(w, s, path, cache, rest, next, h, prev, valid, good))
