import Base
import ./table_address.bend as Addr
import ../laws/move_rules.bend as C
import ../laws/laws.bend as L
import ./four_man_material.bend as M
import ./four_man_index.bend as I
import ./four_man_value.bend as F
import ./material_weight.bend as W
import ./capture_tables.bend as Lower
import ./wdl_trie.bend as T
import ./three_man_graph.bend as G
import ./three_man_index.bend as Three
import ./three_man_value.bend as V
import ./move_exact.bend as E
import ./king_safety.bend as K
import ./castling.bend as Castle

type Layout is Data:
  Layout{pair: M.Pairing, owner: Bool, width: Nat}

def position(layout: Layout, k: Addr.Key, h: Nat) -> C.Position:
  match layout:
    case Layout{pair, owner, _}: I.position(pair, owner, Addr.low(k), h)

def address(layout: Layout, k: Addr.Key) -> Addr.Key:
  match layout:
    case Layout{_, _, width}: T.address(width, Addr.one(), Addr.zero(), k)

def key(layout: Layout, p: C.Position) -> Addr.Key:
  match layout:
    case Layout{pair, _, _}: Addr.small(I.address(I.key(pair, p)))

def usable(layout: Layout, k: Addr.Key, +p: C.Position) -> Bool:
  match layout:
    case Layout{pair, _, _}: (I.used(pair, Addr.low(k)) && Castle.consistent(p)) && Bool.not(W.single(W.pieces(p)))

def enabled(+layout: Layout, +k: Addr.Key) -> Bool:
  usable(layout, k, position(layout, k, 0n))

def stored(on: Bool, result: Unit -> L.WDL) -> L.WDL:
  match on:
    case False{}: L.Draw{}
    case True{}: result(Unit{})

def slot(+layout: Layout, f: Nat, h: Nat, +k: Addr.Key) -> L.WDL:
  stored(enabled(layout, k), u => F.layer(f, position(layout, k, h)))

def Valid(+layout: Layout, +f: Nat, +h: Nat, t: T.Table) -> Data:
  match layout:
    case Layout{+pair, +owner, +width}: T.Good(slot(Layout{pair, owner, width}, f, h), width, Addr.one(), Addr.zero(), t)

def lookup(+layout: Layout, +f: Nat, +h: Nat, +t: T.Table, +k: Addr.Key, valid: Valid(layout, f, h, t)) ->
    {T.read(t, k) == slot(layout, f, h, address(layout, k)) : L.WDL}:
  match layout:
    case Layout{+pair, +owner, +width}: T.correct(slot(Layout{pair, owner, width}, f, h), width, Addr.one(), Addr.zero(), t, k, valid)

def reclock_index(+pair: M.Pairing, +owner: Bool, +k: U32, +h: Nat) ->
    {G.clocked(I.position(pair, owner, k, 0n), h) == I.position(pair, owner, k, h) : C.Position}:
  match k:
    case U32{_}: {==}

def reclock(+layout: Layout, +k: Addr.Key, +h: Nat) -> {G.clocked(position(layout, k, 0n), h) == position(layout, k, h) : C.Position}:
  match layout:
    case Layout{+pair, +owner, _}: reclock_index(pair, owner, Addr.low(k), h)

def same_time(+p: C.Position, +layout: Layout, +k: Addr.Key, +h: Nat,
              same: {G.clocked(p, 0n) == position(layout, k, 0n) : C.Position}) ->
    {G.clocked(p, h) == position(layout, k, h) : C.Position}:
  %G.clock_twice(p, 0n, h) : {_ == position(layout, k, h) : C.Position}
  %Equal.sym(C.Position, G.clocked(p, 0n), position(layout, k, 0n), same) :
    {G.clocked(_, h) == position(layout, k, h) : C.Position}
  reclock(layout, k, h)

# Only an exceptional successor needs its board. Ordinary quiet edges store
# an address, and each capture stores the resolved lower-material result.
type Edges is Data:
  End{}
  Indexed{key: Addr.Key, tail: Edges}
  TwoKeys{a: Addr.Key, b: Addr.Key, tail: Edges}
  ThreeKeys{a: Addr.Key, b: Addr.Key, c: Addr.Key, tail: Edges}
  FourKeys{a: Addr.Key, b: Addr.Key, c: Addr.Key, d: Addr.Key, tail: Edges}
  Fixed{v: L.WDL, tail: Edges}
  Other{p: C.Position, zero: Bool, tail: Edges}

# Store up to four consecutive quiet destinations per allocation.
def prepend(k: Addr.Key, tail: Edges) -> Edges:
  match tail:
    case Indexed{a, t}: TwoKeys{k, a, t}
    case TwoKeys{a, b, t}: ThreeKeys{k, a, b, t}
    case ThreeKeys{a, b, c, t}: FourKeys{k, a, b, c, t}
    case _: Indexed{k, tail}

def quiet(+q: C.Position, +k: Addr.Key, on: Bool,
          eq: Bool, tail: Edges) -> Edges:
  match on eq:
    case True{} True{}: prepend(k, tail)
    case _ _: Other{q, False{}, tail}

def capture(cache: Lower.Cache, +q: C.Position, small: Bool, tail: Edges) -> Edges:
  match small:
    case True{}: Fixed{Lower.score(cache, q), tail}
    case False{}: Other{q, True{}, tail}

def edges(+layout: Layout, +cache: Lower.Cache, rows: E.Rows) -> Edges:
  match rows:
    case Nil{}: End{}
    case C.Played{_, +q, True{}} <> rest: capture(cache, q, W.single(W.pieces(G.clocked(q, 0n))), edges(layout, cache, rest))
    case C.Played{_, +q, False{}} <> rest:
      +k = key(layout, q)
      +a = address(layout, k)
      +decoded = position(layout, a, 0n)
      quiet(q, k, usable(layout, a, decoded), Three.same_position(G.clocked(q, 0n), decoded), edges(layout, cache, rest))

def improve(prev: T.Table, k: Addr.Key, acc: L.WDL) -> L.WDL:
  match acc:
    case L.Win{}: L.Win{}
    case other: L.better(other, L.flip(T.read(prev, k)))

def won(+v: L.WDL) -> {L.Win{} == L.better(L.Win{}, v) : L.WDL}:
  match v:
    case L.Win{}: {==}
    case L.Draw{}: {==}
    case L.Loss{}: {==}

def improve_exact(+prev: T.Table, +k: Addr.Key, +acc: L.WDL) -> {improve(prev, k, acc) == L.better(acc, L.flip(T.read(prev, k))) : L.WDL}:
  match acc:
    case L.Win{}: won(L.flip(T.read(prev, k)))
    case L.Draw{}: {==}
    case L.Loss{}: {==}

def evaluate_with(~fallback: @+f:Nat -> @+p:C.Position -> L.WDL, +f: Nat, +h: Nat, +prev: T.Table, rows: Edges, acc: L.WDL) -> L.WDL:
  match rows:
    case End{}: acc
    case Indexed{k, tail}: evaluate_with(~fallback, f, h, prev, tail, improve(prev, k, acc))
    case TwoKeys{a, b, tail}: evaluate_with(~fallback, f, h, prev, tail, improve(prev, b, improve(prev, a, acc)))
    case ThreeKeys{a, b, c, tail}: evaluate_with(~fallback, f, h, prev, tail, improve(prev, c, improve(prev, b, improve(prev, a, acc))))
    case FourKeys{a, b, c, d, tail}:
      v = improve(prev, b, improve(prev, a, acc))
      evaluate_with(~fallback, f, h, prev, tail, improve(prev, d, improve(prev, c, v)))
    case Fixed{v, tail}: evaluate_with(~fallback, f, h, prev, tail, L.better(acc, L.flip(v)))
    case Other{q, zero, tail}: evaluate_with(~fallback, f, h, prev, tail, L.better(acc, L.flip(fallback(f, G.clocked(q, C.next_clock(h, zero))))))

def prepended_with(~fallback: @+f:Nat -> @+p:C.Position -> L.WDL, +f: Nat, +h: Nat, +prev: T.Table, +k: Addr.Key, +tail: Edges, +acc: L.WDL) ->
    {evaluate_with(~fallback, f, h, prev, prepend(k, tail), acc) == evaluate_with(~fallback, f, h, prev, tail, improve(prev, k, acc)) : L.WDL}:
  match tail:
    case End{}: {==}
    case Indexed{_, _}: {==}
    case TwoKeys{_, _, _}: {==}
    case ThreeKeys{_, _, _, _}: {==}
    case FourKeys{_, _, _, _, _}: {==}
    case Fixed{_, _}: {==}
    case Other{_, _, _}: {==}

def evaluate(+f: Nat, +h: Nat, +prev: T.Table, rows: Edges, acc: L.WDL) -> L.WDL:
  evaluate_with(~F.layer, f, h, prev, rows, acc)

def prepended(+f: Nat, +h: Nat, +prev: T.Table, +k: Addr.Key, +tail: Edges, +acc: L.WDL) ->
    {evaluate(f, h, prev, prepend(k, tail), acc) == evaluate(f, h, prev, tail, improve(prev, k, acc)) : L.WDL}:
  prepended_with(~F.layer, f, h, prev, k, tail, acc)

def active_slot(+layout: Layout, +k: Addr.Key, +f: Nat, +h: Nat, yes: {enabled(layout, k) == True{} : Bool}) ->
    {slot(layout, f, h, k) == F.layer(f, position(layout, k, h)) : L.WDL}:
  %Equal.sym(Bool, enabled(layout, k), True{}, yes) : {stored(_, u => F.layer(f, position(layout, k, h))) == F.layer(f, position(layout, k, h)) : L.WDL}
  {==}

def quiet_value(+layout: Layout, +k: Addr.Key, +q: C.Position, +f: Nat, +h: Nat, +prev: T.Table,
                valid: Valid(layout, f, 1n+h, prev), yes: {enabled(layout, address(layout, k)) == True{} : Bool},
                same: {G.clocked(q, 0n) == position(layout, address(layout, k), 0n) : C.Position}) ->
    {T.read(prev, k) == F.layer(f, G.clocked(q, 1n+h)) : L.WDL}:
  +a = address(layout, k)
  %Equal.sym(C.Position, G.clocked(q, 1n+h), position(layout, a, 1n+h), same_time(q, layout, a, 1n+h, same)) : {T.read(prev, k) == F.layer(f, _) : L.WDL}
  Equal.trans(L.WDL, T.read(prev, k), slot(layout, f, 1n+h, a), F.layer(f, position(layout, a, 1n+h)),
    lookup(layout, f, 1n+h, prev, k, valid), active_slot(layout, a, f, 1n+h, yes))

def quiet_correct(+layout: Layout, +q: C.Position, +k: Addr.Key, +on: Bool,
    +eq: Bool, ok: {Three.same_position(G.clocked(q, 0n), position(layout, address(layout, k), 0n)) == eq : Bool},
    +tail: Edges, +acc: L.WDL, +f: Nat, +h: Nat, +prev: T.Table,
    yes: {enabled(layout, address(layout, k)) == on : Bool}, valid: Valid(layout, f, 1n+h, prev)) ->
    {evaluate(f, h, prev, quiet(q, k, on, eq, tail), acc) ==
     evaluate(f, h, prev, tail, L.better(acc, L.flip(F.layer(f, G.clocked(q, 1n+h))))) : L.WDL}:
  match on eq:
    case True{} True{}:
      e = Three.positions_agree(G.clocked(q, 0n), position(layout, address(layout, k), 0n), ok)
      %Equal.sym(L.WDL, evaluate(f, h, prev, prepend(k, tail), acc), evaluate(f, h, prev, tail, improve(prev, k, acc)), prepended(f, h, prev, k, tail, acc)) :
        {_ == evaluate(f, h, prev, tail, L.better(acc, L.flip(F.layer(f, G.clocked(q, 1n+h))))) : L.WDL}
      %Equal.sym(L.WDL, improve(prev, k, acc), L.better(acc, L.flip(T.read(prev, k))), improve_exact(prev, k, acc)) :
        {evaluate(f, h, prev, tail, _) == evaluate(f, h, prev, tail, L.better(acc, L.flip(F.layer(f, G.clocked(q, 1n+h))))) : L.WDL}
      Equal.cong(L.WDL, L.WDL, v => evaluate(f, h, prev, tail, L.better(acc, L.flip(v))), T.read(prev, k),
        F.layer(f, G.clocked(q, 1n+h)), quiet_value(layout, k, q, f, h, prev, valid, yes, e))
    case True{} False{}: {==}
    case False{} _: {==}

def capture_correct(+cache: Lower.Cache, +q: C.Position, +small: Bool, +tail: Edges, +acc: L.WDL, +f: Nat, +h: Nat, +prev: T.Table,
    yes: {W.single(W.pieces(G.clocked(q, 0n))) == small : Bool}, good: Lower.Good(cache)) ->
    {evaluate(f, h, prev, capture(cache, q, small, tail), acc) ==
     evaluate(f, h, prev, tail, L.better(acc, L.flip(F.layer(f, G.clocked(q, 0n))))) : L.WDL}:
  match small:
    case False{}: {==}
    case True{}:
      +p = G.clocked(q, 0n)
      same = Equal.trans(L.WDL, Lower.score(cache, q), V.value(p), F.layer(f, p), Lower.correct(cache, q, good),
        Equal.sym(L.WDL, F.layer(f, p), V.value(p), F.small_score(f, p, yes)))
      Equal.cong(L.WDL, L.WDL, v => evaluate(f, h, prev, tail, L.better(acc, L.flip(v))), Lower.score(cache, q), F.layer(f, p), same)

def edge_step(+layout: Layout, +cache: Lower.Cache, +row: C.MoveResult, +rows: E.Rows, +acc: L.WDL, +f: Nat, +h: Nat, +prev: T.Table,
              valid: Valid(layout, f, 1n+h, prev), good: Lower.Good(cache)) ->
    {evaluate(f, h, prev, edges(layout, cache, row <> rows), acc) ==
     evaluate(f, h, prev, edges(layout, cache, rows), L.better(acc, L.flip(F.layer(f, L.child(G.advance(h, row)))))) : L.WDL}:
  match row:
    case C.Played{_, +q, True{}}: capture_correct(cache, q, W.single(W.pieces(G.clocked(q, 0n))), edges(layout, cache, rows), acc, f, h, prev, {==}, good)
    case C.Played{_, +q, False{}}:
      +k = key(layout, q)
      +a = address(layout, k)
      quiet_correct(layout, q, k, enabled(layout, a), Three.same_position(G.clocked(q, 0n), position(layout, a, 0n)), {==},
        edges(layout, cache, rows), acc, f, h, prev, {==}, valid)

def correct(+layout: Layout, +cache: Lower.Cache, +rows: E.Rows, +acc: L.WDL, +f: Nat, +h: Nat, +prev: T.Table,
            +valid: Valid(layout, f, 1n+h, prev), +good: Lower.Good(cache)) ->
    {evaluate(f, h, prev, edges(layout, cache, rows), acc) == F.fold(f, G.rows(h, rows), acc) : L.WDL}:
  match rows:
    case Nil{}: Equal.sym(L.WDL, F.fold(f, [], acc), acc, F.fold_empty(f, acc))
    case +r <> +rest:
      +head = G.advance(h, r)
      +next = L.better(acc, L.flip(F.layer(f, L.child(head))))
      %Equal.sym(L.WDL, F.fold(f, head <> G.rows(h, rest), acc), F.fold(f, G.rows(h, rest), next), F.fold_step(f, head, G.rows(h, rest), acc)) :
        {evaluate(f, h, prev, edges(layout, cache, r <> rest), acc) == _ : L.WDL}
      Equal.trans(L.WDL, evaluate(f, h, prev, edges(layout, cache, r <> rest), acc), evaluate(f, h, prev, edges(layout, cache, rest), next),
        F.fold(f, G.rows(h, rest), next), edge_step(layout, cache, r, rest, acc, f, h, prev, valid, good), correct(layout, cache, rest, next, f, h, prev, valid, good))
