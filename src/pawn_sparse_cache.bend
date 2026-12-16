import Base
import ./three_man_value.bend as Val
import ./three_man_move.bend as Move
import ./three_man_moves_fast.bend as Fast
import ./three_man_edges.bend as Edge
import ./four_man_value.bend as Layer
import ./previous_mover.bend as Previous
import ./pending_edges.bend as Pending
import ./fixed_board.bend as Fixed
import ./fixed_move.bend as Child
import ./fixed_target.bend as Check
import ./material_weight.bend as W
import ./small_address.bend as Short
import ../laws/laws.bend as L
import ../laws/move_rules.bend as C
import ./sparse_moves.bend as P
import ./sparse_board.bend as B
import ./sparse_index.bend as X
import ./occupied_squares.bend as S
import ./table_address.bend as A
import ./wdl_trie.bend as T
import ./pawn_cache.bend as Cache
import ./pawn_index.bend as I
import ./pawn_sparse_index.bend as Z
import ./pawn_value.bend as V
import ./table_layout.bend as Plane
import ./three_man_index.bend as Index
import ./three_man_graph.bend as G
import ./three_man_layers.bend as Three
import ./capture_tables.bend as Lower
import ./four_man_sparse_edges.bend as Edges
import ./four_man_sparse_index.bend as Sparse
import ./four_man_index.bend as F
import ./four_man_material.bend as M
import ./four_man_graph.bend as D
import ./four_man_table.bend as Four
import ./three_man_sparse.bend as One

# Captures, pushes and promotions are clock-zero probes. Compute both
# the directory key and the round-trip check on the sparse board.
def zero(p: P.Position) -> C.Position: G.clocked(P.expand(p), 0n)

def men(b: B.Board, +s: U32) -> I.Men:
  match b:
    case B.End{_}: I.Empty{}
    case B.Occupied{n, w, k, t}:
      +v = S.offset(n, s)
      I.include(w, v, k, men(t, U32.inc(v)))

def skip(+n: Nat, +t: C.Board, +s: U32) ->
    {I.men(t, S.offset(n, s)) == I.men(B.blanks(n, t), s) : I.Men}:
  match n:
    case 0n: {==}
    case 1n++j: skip(j, t, U32.inc(s))

def men_exact(+b: B.Board, +s: U32) -> {men(b, s) == I.men(B.expand(b), s) : I.Men}:
  match b:
    case B.End{+n}: skip(n, [], s)
    case B.Occupied{+n, +w, +k, +t}:
      +v = S.offset(n, s)
      %skip(n, C.Man{w, k} <> B.expand(t), s) : {men(b, s) == _ : I.Men}
      Equal.cong(I.Men, I.Men, x => I.include(w, v, k, x), men(t, U32.inc(v)), I.men(B.expand(t), U32.inc(v)), men_exact(t, U32.inc(v)))

def key(p: P.Position) -> A.Key:
  match p:
    case P.Pos{b, _, _, ep, _}: Cache.men_key(men(b, 0), ep)

def key_exact(+p: P.Position) -> {key(p) == Cache.key(zero(p)) : A.Key}:
  match p:
    case P.Pos{+b, _, _, +ep, _}:
      Equal.cong(I.Men, A.Key, m => Cache.men_key(m, ep), men(b, 0), I.men(B.expand(b), 0), men_exact(b, 0))

# The small-plane move loop only needs the first four occupied squares.
# Decline the shortcut if the board or material requires more storage.
def Hint() -> Data: Maybe<&2, I.Men>

def stop(t: B.Board, s: U32) -> Hint:
  match t:
    case B.End{_}: Some{I.Empty{}}
    case B.Occupied{_, _, _, _}: None{}

def add(w: Bool, s: U32, k: C.KindOfMan, rest: Hint) -> Hint:
  match rest:
    case None{}: None{}
    case Some{m}: Some{I.include(w, s, k, m)}

def scan(~more: B.Board -> U32 -> Hint, b: B.Board, s: U32) -> Hint:
  match b:
    case B.End{_}: Some{I.Empty{}}
    case B.Occupied{n, w, k, t}:
      +a = S.offset(n, s)
      add(w, a, k, more(t, U32.inc(a)))

def one(b: B.Board, s: U32) -> Hint: scan(~stop, b, s)
def two(b: B.Board, s: U32) -> Hint: scan(~one, b, s)
def three(b: B.Board, s: U32) -> Hint: scan(~two, b, s)

def Listed(m: Hint, +b: B.Board, +s: U32) -> Data:
  match m:
    case None{}: Unit
    case Some{x}: {x == men(b, s) : I.Men}

def stopped(+b: B.Board, +s: U32) -> Listed(stop(b, s), b, s):
  match b:
    case B.End{_}: {==}
    case B.Occupied{_, _, _, _}: Unit{}

def added(+n: Nat, +w: Bool, +k: C.KindOfMan, +t: B.Board, +s: U32, +m: Hint, ok: Listed(m, t, U32.inc(S.offset(n, s)))) ->
    Listed(add(w, S.offset(n, s), k, m), B.Occupied{n, w, k, t}, s):
  match m:
    case None{}: Unit{}
    case Some{+x}:
      +a = S.offset(n, s)
      Equal.cong(I.Men, I.Men, v => I.include(w, a, k, v), x, men(t, U32.inc(a)), ok)

def scanned(~more: B.Board -> U32 -> Hint, +b: B.Board, +s: U32,
            next: @+t:B.Board -> @+a:U32 -> Listed(more(t, a), t, a)) ->
    Listed(scan(~more, b, s), b, s):
  match b:
    case B.End{_}: {==}
    case B.Occupied{+n, +w, +k, +t}:
      +a = U32.inc(S.offset(n, s))
      added(n, w, k, t, s, more(t, a), next(t, a))

def address(m: I.Men, ep: U32) -> Maybe<&2, A.Key>:
  match m:
    case I.Grouped{_}: None{}
    case _: Some{Cache.ordinary_key(m, ep)}

def resolve(m: Hint, ep: U32) -> Maybe<&2, A.Key>:
  match m:
    case None{}: None{}
    case Some{v}: address(v, ep)

def hint(p: P.Position) -> Maybe<&2, A.Key>:
  match p:
    case P.Pos{b, _, _, ep, _}: resolve(scan(~three, b, 0), ep)

def Accurate(v: Maybe<&2, A.Key>, k: A.Key) -> Data:
  match v:
    case None{}: Unit
    case Some{j}: {j == k : A.Key}

def addressed(+m: I.Men, +ep: U32) -> Accurate(address(m, ep), Cache.men_key(m, ep)):
  match m:
    case I.Empty{}: {==}
    case I.One{_, _, _}: {==}
    case I.Two{_, _, _, _, _, _}: {==}
    case I.Grouped{_}: Unit{}

def resolved(+m: Hint, +b: B.Board, +ep: U32, ok: Listed(m, b, 0)) ->
    Accurate(resolve(m, ep), Cache.men_key(men(b, 0), ep)):
  match m:
    case None{}: Unit{}
    case Some{+v}:
      %ok : Accurate(address(v, ep), Cache.men_key(_, ep))
      addressed(v, ep)

def accurate(+p: P.Position) -> Accurate(hint(p), key(p)):
  match p:
    case P.Pos{+b, _, _, +ep, _}:
      resolved(scan(~three, b, 0), b, ep, scanned(~three, b, 0, +t => +a =>
        scanned(~two, t, a, +u => +x => scanned(~one, u, x, +v => +y =>
          scanned(~stop, v, y, +r => +z => stopped(r, z))))))

# The fast lookup returns only a score. The directory and its large tables
# stay borrowed for the whole traversal. Fall back to the reference read
# on an absent entry or a rejected round trip.
def Answer() -> Data: Maybe<&2, L.WDL>

def Good(a: Answer, v: L.WDL) -> Data:
  match a:
    case None{}: Unit
    case Some{x}: {x == v : L.WDL}

def hit(t: T.Table, k: A.Key, on: Bool, same: Bool) -> Answer:
  match on same:
    case True{} True{}: Some{Short.read(t, k)}
    case _ _: None{}

def hit_exact(+t: T.Table, +p: P.Position, +k: A.Key, +on: Bool, +same: Bool) ->
    Good(hit(t, k, on, same), Cache.hit(t, zero(p), k, on, same)):
  match on same:
    case True{} True{}: Short.read_exact(t,k)
    case True{} False{}: Unit{}
    case False{} _: Unit{}

def fixed_key(+c: Bool, +s: I.Layout, +p: P.Position) ->
    {Z.key(c, s, p) == Plane.key(Z.layout(c, s), zero(p)) : A.Key}:
  match p:
    case P.Pos{_, _, _, _, _}: Z.key_exact(c, s, p)

# The producer proves that every zeroing child passed its king check.
# A matching slot has the same board and turn. Reuse that fact instead
# of evaluating attacks again at every pawn push and promotion.
def Legal(+p: P.Position) -> Data: {Previous.safe(zero(p)) == True{} : Bool}

def retained(+p: P.Position, +q: Fixed.Target, legal: Legal(p),
             eq: {X.equal(p, P.sparse(q)) == True{} : Bool}) ->
    {Check.previous(q) == True{} : Bool}:
  +r = P.sparse(q)
  +v = P.expand(r)
  same = Equal.trans(Bool, Index.same_position(zero(p), v), X.equal(p, r), True{},
                      Equal.sym(Bool, X.equal(p, r), Index.same_position(zero(p), v), X.equal_exact(p, r)), eq)
  %Equal.sym(Bool, Check.previous(q), Previous.sparse(r), Check.previous_exact(q)) : {_ == True{} : Bool}
  %Equal.sym(Bool, Previous.sparse(r), Previous.safe(v), Previous.sparse_exact(r)) : {_ == True{} : Bool}
  %Index.positions_agree(zero(p), v, same) : {Previous.safe(_) == True{} : Bool}
  legal

def absent(+t: T.Table, +k: A.Key, +on: Bool) -> {hit(t, k, on, False{}) == None{} : Answer}:
  match on:
    case True{}: {==}
    case False{}: {==}

def unchanged(~small: Nat -> Bool, +t: T.Table, +p: P.Position, +k: A.Key, +on: Bool, +q: Fixed.Target, +same: Bool,
              legal: Legal(p), eq: {X.equal(p, P.sparse(q)) == same : Bool}) ->
    {hit(t, k, Check.usable(~small, on, q), same) == hit(t, k, Check.active(~small, on, q), same) : Answer}:
  match on same:
    case False{} _: {==}
    case True{} False{}:
      +a = Check.usable(~small, on, q)
      +b = Check.active(~small, on, q)
      Equal.trans(Answer, hit(t, k, a, False{}), None{}, hit(t, k, b, False{}),
        absent(t, k, a), Equal.sym(Answer, hit(t, k, b, False{}), None{}, absent(t, k, b)))
    case True{} True{}:
      +a = Check.usable(~small, on, q)
      %Equal.sym(Bool, Check.previous(q), True{}, retained(p, q, legal, eq)) :
        {hit(t, k, a, same) == hit(t, k, a && _, same) : Answer}
      Equal.cong(Bool, Answer, v => hit(t, k, v, same), a, a && True{}, Pending.and_true(a))

def visit(~small: Nat -> Bool, t: T.Table, p: P.Position, k: A.Key, on: Bool, +q: Fixed.Target) -> Answer:
  hit(t, k, Check.usable(~small, on, q), Check.raw(p, q))

def visited(~small: Nat -> Bool, +t: T.Table, +p: P.Position, +k: A.Key, +on: Bool, +q: Fixed.Target, legal: Legal(p)) ->
    {visit(~small, t, p, k, on, q) == hit(t, k, Check.active(~small, on, q), X.equal(p, P.sparse(q))) : Answer}:
  %Equal.sym(Bool, Check.raw(p, q), X.equal(p, P.sparse(q)), Check.raw_exact(p, q)) :
    {hit(t, k, Check.usable(~small, on, q), _) == hit(t, k, Check.active(~small, on, q), X.equal(p, P.sparse(q))) : Answer}
  unchanged(~small, t, p, k, on, q, X.equal(p, P.sparse(q)), legal, {==})

def plane(w: Nat, s: Plane.Layout, ep: U32, t: T.Table, +p: P.Position) -> Answer:
  match s:
    case Plane.Layout{+c, Plane.FixedPawns{+l}}:
      +k = Z.key(c, l, p)
      +a = Short.clip(w, k)
      visit(~V.legacy, t, p, k, Z.candidate(c, l, a), Z.target(c, l, a, ep))
    case Plane.Layout{_, Plane.Grouped{_, _}}: None{}

def plane_exact(+w: Nat, +s: Plane.Layout, +ep: U32, +t: T.Table, +p: P.Position, legal: Legal(p)) ->
    Good(plane(w, s, ep, t, p), Cache.read_plane(w, s, ep, t, zero(p))):
  match s:
    case Plane.Layout{_, Plane.Grouped{_, _}}: Unit{}
    case Plane.Layout{+c, Plane.FixedPawns{+l}}:
      +k = Z.key(c, l, p)
      +a = T.address(w, A.one(), A.zero(), k)
      +q = Z.position(c, l, a, ep)
      +on = Z.usable(c, l, a, q)
      %fixed_key(c, l, p) : Good(plane(w, s, ep, t, p), Cache.hit(t, zero(p), _, Plane.usable(s, T.address(w, A.one(), A.zero(), _), Plane.position(s, T.address(w, A.one(), A.zero(), _), ep, 0n)), Index.same_position(zero(p), Plane.position(s, T.address(w, A.one(), A.zero(), _), ep, 0n))))
      %Z.decoded(c, l, a, ep) : Good(plane(w, s, ep, t, p), Cache.hit(t, zero(p), k, Plane.usable(s, a, _), Index.same_position(zero(p), _)))
      %Z.usable_exact(c, l, a, q) : Good(plane(w, s, ep, t, p), Cache.hit(t, zero(p), k, _, Index.same_position(zero(p), P.expand(q))))
      %X.equal_exact(p, q) : Good(plane(w, s, ep, t, p), Cache.hit(t, zero(p), k, on, _))
      +test = Z.candidate(c, l, a)
      +dest = Z.target(c, l, a, ep)
      %Equal.sym(A.Key, Short.clip(w, k), a, Short.clipped(w, k)) :
        Good(visit(~V.legacy, t, p, k, Z.candidate(c, l, _), Z.target(c, l, _, ep)), Cache.hit(t, zero(p), k, on, X.equal(p, q)))
      %Equal.sym(Answer, visit(~V.legacy, t, p, k, test, dest), hit(t, k, Check.active(~V.legacy, test, dest), X.equal(p, q)),
        visited(~V.legacy, t, p, k, test, dest, legal)) : Good(_, Cache.hit(t, zero(p), k, on, X.equal(p, q)))
      %Equal.sym(Bool, Check.active(~V.legacy, test, dest), on, Z.selected(test, dest)) :
        Good(hit(t, k, _, X.equal(p, q)), Cache.hit(t, zero(p), k, on, X.equal(p, q)))
      hit_exact(t, p, k, on, X.equal(p, q))

def accept(ok: Bool, v: L.WDL) -> Answer:
  match ok:
    case False{}: None{}
    case True{}: Some{v}

def accepted(+ok: Bool, +v: L.WDL, +p: P.Position) ->
    Good(accept(ok, v), Lower.resolve(ok, p, v)):
  match ok:
    case False{}: Unit{}
    case True{}: {==}

def row(+p: P.Position, m: Maybe<&2, Three.Entry>) -> Answer:
  match m:
    case None{}: None{}
    case Some{Three.Row{k, v}}: accept(Check.raw(p, One.target(k)), v)

def row_exact(+p: P.Position, +m: Maybe<&2, Three.Entry>) ->
    Good(row(p, m), Lower.read(p, m)):
  match m:
    case None{}: Unit{}
    case Some{Three.Row{+k, +v}}:
      %Equal.sym(Bool,Check.raw(p,One.target(k)),X.equal(p,One.position(k)),Check.raw_exact(p,One.target(k))) :
        Good(accept(_,v),Lower.read(p,m))
      accepted(X.equal(p, One.position(k)), v, p)

def single(t: Three.Table, +p: P.Position, n: Nat) -> Answer:
  match n:
    case 1n: row(p, Three.find(t, One.key(p)))
    case _: None{}

def single_exact(+t: Three.Table, +p: P.Position, +n: Nat) ->
    Good(single(t, p, n), Cache.single(zero(p), t, n)):
  match n:
    case 0n: Unit{}
    case 1n:
      %Lower.cached_exact(t, p) : Good(single(t, p, n), _)
      row_exact(p, Three.find(t, One.key(p)))
    case 2n+_: Unit{}

def promoted_exact(+t: T.Table, +p: P.Position, +k: A.Key, +on: Bool, +same: Bool) ->
    Good(hit(t, k, on, same), Four.cached(t, zero(p), k, on, same)):
  match on same:
    case True{} True{}: Short.read_exact(t,k)
    case True{} False{}: Unit{}
    case False{} _: Unit{}

def side(w: Nat, pair: M.Pairing, owner: Bool, t: T.Table, +p: P.Position, +k: A.Key) -> Answer:
  +l = {D.Layout{pair, owner, w} : D.Layout}
  +a = D.slot_address(l, k)
  visit(~W.single, t, p, k, D.candidates(l, a), Edges.target(l, a))

def confirm(w: Nat, pair: M.Pairing, s: Four.Side, +p: P.Position, +k: A.Key) -> Answer:
  match s:
    case Four.Side{owner, t}: side(w, pair, owner, t, p, k)

def side_exact(+w: Nat, +pair: M.Pairing, +s: Four.Side, +p: P.Position, +k: A.Key, legal: Legal(p)) ->
    Good(confirm(w, pair, s, p, k), Four.read(w, pair, s, zero(p), k)):
  match s:
    case Four.Side{+owner, +t}:
      +l = {D.Layout{pair, owner, w} : D.Layout}
      +a = D.address(l, k)
      +q = Edges.position(l, a)
      +on = Edges.usable(D.candidates(l, a), u => q)
      %Edges.decoded(l, a) : Good(confirm(w, pair, s, p, k), Four.cached(t, zero(p), k, D.usable(l, a, _), Index.same_position(zero(p), _)))
      %Edges.usable_exact(D.candidates(l, a), u => q) : Good(confirm(w, pair, s, p, k), Four.cached(t, zero(p), k, _, Index.same_position(zero(p), P.expand(q))))
      %X.equal_exact(p, q) : Good(confirm(w, pair, s, p, k), Four.cached(t, zero(p), k, on, _))
      +test = D.candidates(l, a)
      +dest = Edges.target(l, a)
      %Equal.sym(A.Key, D.slot_address(l, k), a, D.addressed(l, k)) :
        Good(visit(~W.single, t, p, k, D.candidates(l, _), Edges.target(l, _)), Four.cached(t, zero(p), k, on, X.equal(p, q)))
      %Equal.sym(Answer, visit(~W.single, t, p, k, test, dest), hit(t, k, Check.active(~W.single, test, dest), X.equal(p, q)),
        visited(~W.single, t, p, k, test, dest, legal)) : Good(_, Four.cached(t, zero(p), k, on, X.equal(p, q)))
      %Equal.sym(Bool, Check.active(~W.single, test, dest), on, Edges.selected(test, dest)) :
        Good(hit(t, k, _, X.equal(p, q)), Four.cached(t, zero(p), k, on, X.equal(p, q)))
      promoted_exact(t, p, k, on, X.equal(p, q))

def select(w: Nat, pair: M.Pairing, t: Four.Tables, owner: Bool, p: P.Position, k: A.Key) -> Answer:
  match t owner:
    case Four.WhiteFirst{a} _: side(w, pair, True{}, a, p, k)
    case Four.Shared{a} _: side(w, pair, owner, a, p, k)
    case Four.Both{a, _} True{}: side(w, pair, True{}, a, p, k)
    case Four.Both{_, b} False{}: side(w, pair, False{}, b, p, k)

def selected(+w: Nat, +a: M.Pairing, +t: Four.Tables, +owner: Bool, +p: P.Position, +k: A.Key) ->
    {select(w, a, t, owner, p, k) == confirm(w, a, Four.side(t, owner), p, k) : Answer}:
  match t owner:
    case Four.WhiteFirst{_} _: {==}
    case Four.Shared{_} True{}: {==}
    case Four.Shared{_} False{}: {==}
    case Four.Both{_, _} True{}: {==}
    case Four.Both{_, _} False{}: {==}

def pair_key(+a: M.Pairing, +p: P.Position) -> {Sparse.key(a, p) == F.key(a, zero(p)) : U32}:
  match p:
    case P.Pos{_, _, _, _, _}: Sparse.key_exact(a, p)

def pair(+w: Nat, +a: M.Pairing, t: Four.Tables, +p: P.Position, small: Bool) -> Answer:
  match small:
    case False{}: None{}
    case True{}:
      +raw = Sparse.key(a, p)
      select(w, a, t, F.owner(raw), p, A.small(F.index(w, a, F.owner(raw), raw)))

def pair_exact(+w: Nat, +a: M.Pairing, +t: Four.Tables, +p: P.Position, +small: Bool, legal: Legal(p)) ->
    Good(pair(w, a, t, p, small), Cache.pair_score(w, a, t, zero(p), small)):
  match small:
    case False{}: Unit{}
    case True{}:
      +raw = Sparse.key(a, p)
      %Equal.sym(Nat, C.clock(zero(p)), 0n, G.time(P.expand(p), 0n)) : Good(pair(w, a, t, p, small), Four.score(w, a, t, _, zero(p)))
      %pair_key(a, p) : Good(pair(w, a, t, p, small), Four.read(w, a, Four.side(t, F.owner(_)), zero(p), A.small(F.index(w, a, F.owner(_), _))))
      +o = F.owner(raw)
      +k = A.small(F.index(w, a, o, raw))
      %Equal.sym(Answer, select(w, a, t, o, p, k), confirm(w, a, Four.side(t, o), p, k), selected(w, a, t, o, p, k)) : Good(_, Four.read(w, a, Four.side(t, o), zero(p), k))
      side_exact(w, a, Four.side(t, o), p, k, legal)

def read(e: Cache.Entry, +p: P.Position) -> Answer:
  match e:
    case Cache.Slice{w, s, ep, t}: plane(w, s, ep, t, p)
    case Cache.ReflectedSlice{w, s, ep, t}: plane(w, s, ep, t, p)
    case Cache.Single{t}: single(t, p, Edges.weight(p))
    case Cache.Pair{w, a, t}: pair(w, a, t, p, V.legacy(Edges.weight(p)))

def read_exact(+e: Cache.Entry, +p: P.Position, legal: Legal(p)) -> Good(read(e, p), Cache.read(e, zero(p))):
  match e:
    case Cache.Slice{+w, +s, +ep, +t}: plane_exact(w, s, ep, t, p, legal)
    case Cache.ReflectedSlice{+w, +s, +ep, +t}: plane_exact(w, s, ep, t, p, legal)
    case Cache.Single{+t}:
      %Edges.weight_exact(p) : Good(read(e, p), Cache.single(zero(p), t, _))
      single_exact(t, p, Edges.weight(p))
    case Cache.Pair{+w, +a, +t}:
      %Edges.weight_exact(p) : Good(read(e, p), Cache.pair_score(w, a, t, zero(p), V.legacy(_)))
      pair_exact(w, a, t, p, V.legacy(Edges.weight(p)), legal)

# The outer option distinguishes an empty branch from a rejected entry.
def Found() -> Data: Maybe<&2, Answer>

def option(m: Maybe<&2, Cache.Entry>, p: P.Position) -> Found:
  match m:
    case None{}: None{}
    case Some{e}: Some{read(e, p)}

def seek(b: Cache.Book, +k: A.Key, high: Bool, p: P.Position) -> Found:
  match b high:
    case Cache.Empty{} _: None{}
    case Cache.Leaf{e} _: Some{read(e, p)}
    case Cache.Branch{l, _} False{}:
      +next = A.half(k)
      seek(l, next, A.odd(next), p)
    case Cache.Branch{_, r} True{}:
      +next = A.half(k)
      seek(r, next, A.odd(next), p)

def sought(+b: Cache.Book, +k: A.Key, +high: Bool, +p: P.Position) ->
    {seek(b, k, high, p) == option(Cache.seek(b, k, high), p) : Found}:
  match b high:
    case Cache.Empty{} _: {==}
    case Cache.Leaf{_} _: {==}
    case Cache.Branch{+l, _} False{}: sought(l, A.half(k), A.odd(A.half(k)), p)
    case Cache.Branch{_, +r} True{}: sought(r, A.half(k), A.odd(A.half(k)), p)

def lower(m: Found) -> Answer:
  match m:
    case Some{v}: v
    case None{}: None{}

def lower_exact(+m: Maybe<&2, Cache.Entry>, +p: P.Position, legal: Legal(p)) ->
    Good(lower(option(m, p)), Cache.from_entry(m, zero(p), u => V.value(zero(p)))):
  match m:
    case Some{+e}: read_exact(e, p, legal)
    case None{}: Unit{}

def lookup(m: Found, b: Cache.Book, +k: A.Key, p: P.Position) -> Answer:
  match m:
    case Some{v}: v
    case None{}: lower(seek(b, k, A.odd(k), p))

def lookup_exact(+m: Maybe<&2, Cache.Entry>, +b: Cache.Book, +k: A.Key, +p: P.Position, legal: Legal(p)) ->
    Good(lookup(option(m, p), b, k, p), Cache.from_entry(m, zero(p), u => Cache.from_entry(Cache.find(b, k), zero(p), v => V.value(zero(p))))):
  match m:
    case Some{+e}: read_exact(e, p, legal)
    case None{}:
      +t = Cache.from_entry(Cache.find(b, k), zero(p), u => V.value(zero(p)))
      %Equal.sym(Found, seek(b, k, A.odd(k), p), option(Cache.find(b, k), p), sought(b, k, A.odd(k), p)) : Good(lower(_), t)
      lower_exact(Cache.find(b, k), p, legal)

def search(c: Cache.Stock, +k: A.Key, on: Bool, +p: P.Position) -> Answer:
  match c on:
    case Cache.Stock{l, a} _: lookup(seek(a, k, A.odd(k), p), l, k, p)
    case Cache.Cached{_, e, _} True{}: read(e, p)
    case Cache.Cached{_, _, +tail} False{}: search(tail, k, Cache.matches(tail, k), p)

def search_exact(+c: Cache.Stock, +k: A.Key, +on: Bool, +p: P.Position, legal: Legal(p)) ->
    Good(search(c, k, on, p), Cache.search(c, k, on, zero(p))):
  match c on:
    case Cache.Stock{+l, +a} _:
      %Equal.sym(Found, seek(a, k, A.odd(k), p), option(Cache.find(a, k), p), sought(a, k, A.odd(k), p)) :
        Good(lookup(_, l, k, p), Cache.lookup(a, l, k, zero(p)))
      lookup_exact(Cache.find(a, k), l, k, p, legal)
    case Cache.Cached{_, +e, _} True{}: read_exact(e, p, legal)
    case Cache.Cached{_, _, +tail} False{}: search_exact(tail, k, Cache.matches(tail, k), p, legal)

def located(+c: Cache.Stock, p: P.Position, v: Maybe<&2, A.Key>) -> Answer:
  match v:
    case None{}: None{}
    case Some{+k}: search(c, k, Cache.matches(c, k), p)

def probe(c: Cache.Stock, +p: P.Position) -> Answer: located(c, p, hint(p))

def located_exact(+c: Cache.Stock, +p: P.Position, +v: Maybe<&2, A.Key>, ok: Accurate(v, key(p)), legal: Legal(p)) ->
    Good(located(c, p, v), Cache.reset(c, P.expand(p))):
  match v:
    case None{}: Unit{}
    case Some{+k}:
      %Equal.trans(A.Key, k, key(p), Cache.key(zero(p)), ok, key_exact(p)) :
        Good(located(c, p, v), Cache.search(c, _, Cache.matches(c, _), zero(p)))
      search_exact(c, k, Cache.matches(c, k), p, legal)

def sound(+c: Cache.Stock, +p: P.Position, legal: Legal(p)) -> Good(probe(c, p), Cache.reset(c, P.expand(p))):
  located_exact(c, p, hint(p), accurate(p), legal)

# Capturing the last pawn leaves no material key to look up. Use the
# same sparse terminal test as a capture of the last officer, including
# its explicit mate check for a checked position.
def bare(p: P.Position) -> L.WDL:
  match p:
    case P.Pos{b,w,r,e,_}:
      +q = {P.Pos{b,w,r,e,0n} : P.Position}
      One.terminal(P.checked(q),q)

def bare_exact(+p: P.Position) -> {bare(p) == Val.terminal(zero(p)) : L.WDL}:
  match p:
    case P.Pos{+b,+w,+r,+e,_}:
      +q = {P.Pos{b,w,r,e,0n} : P.Position}
      +on = P.checked(q)
      +v = P.expand(q)
      Equal.trans(L.WDL,bare(p),Edge.terminal(on,v),Val.terminal(v),One.terminal_exact(on,b,w,r,e),
        Edge.terminal_exact(on,v,Equal.sym(Bool,on,L.in_check(v),
          Equal.trans(Bool,on,Fast.in_check(v),L.in_check(v),P.checked_exact(q),Fast.check_exact(v)))))

def kings(+p: C.Position, +n: Nat, eq: {W.pieces(p) == n : Nat}, now: W.Le(n,0n)) -> {Val.terminal(p) == V.value(p) : L.WDL}:
  +size = W.pieces(p)
  +none = W.lower(n,size,0n,Equal.sym(Nat,size,n,eq),now)
  +room = W.weaken(size,0n,none)
  +inactive = Val.no_extra(p,Equal.trans(Bool,Move.active(p),Nat.is_eq(size,1n),False{},
    Val.activity(p,room),Val.empty_count(size,none)))
  +f = Nat.sub(100n,C.clock(p))
  +a = Val.inactive(f,p,inactive)
  +b = Layer.small_score(f,p,W.small(size,room))
  +d = V.old_score(p,V.old(size,W.weaken(size,1n,room)))
  Equal.sym(L.WDL,V.value(p),Val.terminal(p),
    Equal.trans(L.WDL,V.value(p),Layer.value(p),Val.terminal(p),d,
      Equal.trans(L.WDL,Layer.value(p),Val.value(p),Val.terminal(p),b,a)))

def miss(n: Nat, c: Cache.Stock, +p: P.Position) -> L.WDL:
  match n:
    case 0n: bare(p)
    case 1n+_: Cache.reset(c,P.expand(p))

def missed(+n: Nat, +c: Cache.Stock, +p: P.Position, eq: {W.pieces(zero(p)) == n : Nat}, valid: Cache.Sound(c)) ->
    {miss(n,c,p) == Cache.reset(c,P.expand(p)) : L.WDL}:
  match n:
    case 1n+_: {==}
    case 0n:
      +v = zero(p)
      Equal.trans(L.WDL,bare(p),V.value(v),Cache.reset(c,P.expand(p)),
        Equal.trans(L.WDL,bare(p),Val.terminal(v),V.value(v),bare_exact(p),kings(v,0n,eq,Unit{})),
        Equal.sym(L.WDL,Cache.reset(c,P.expand(p)),V.value(v),Cache.reset_correct(c,P.expand(p),valid)))

def finish(a: Answer, c: Cache.Stock, +p: P.Position) -> L.WDL:
  match a:
    case Some{v}: v
    case None{}: miss(Edges.weight(p),c,p)

def finished(+a: Answer, +c: Cache.Stock, +p: P.Position, good: Good(a, Cache.reset(c, P.expand(p))), valid: Cache.Sound(c)) ->
    {finish(a, c, p) == Cache.reset(c, P.expand(p)) : L.WDL}:
  match a:
    case Some{_}: good
    case None{}: missed(Edges.weight(p),c,p,Equal.sym(Nat,Edges.weight(p),W.pieces(zero(p)),Edges.weight_exact(p)),valid)

def reset(+c: Cache.Stock, +p: P.Position) -> L.WDL:
  finish(probe(c, p), c, p)

def exact(+c: Cache.Stock, +p: P.Position, legal: Legal(p), valid: Cache.Sound(c)) -> {reset(c, p) == Cache.reset(c, P.expand(p)) : L.WDL}:
  finished(probe(c, p), c, p, sound(c, p, legal),valid)

# A cached reset is usable only when the full child agrees with
# the decoded position. Otherwise try the general directory.
def by_key(w: Nat, +c: Bool, +l: I.Layout, ep: U32, t: T.Table, p: P.Child, +k: A.Key) -> Answer:
  +a = Short.clip(w, k)
  +q = Z.target(c, l, a, ep)
  hit(t, k, Check.usable(~V.legacy, Z.candidate(c, l, a), q), Check.equal(p, q))

def direct(w: Nat, s: Plane.Layout, ep: U32, t: T.Table, +p: P.Child) -> Answer:
  match s:
    case Plane.Layout{+c, Plane.FixedPawns{+l}}: by_key(w, c, l, ep, t, p, Z.child_key(c, l, p))
    case Plane.Layout{_, Plane.Grouped{_, _}}: None{}

def direct_exact(+w: Nat, +s: Plane.Layout, +ep: U32, +t: T.Table, +p: P.Child) ->
    {direct(w, s, ep, t, p) == plane(w, s, ep, t, P.position(p)) : Answer}:
  match s:
    case Plane.Layout{+c, Plane.FixedPawns{+l}}:
      +v = P.position(p)
      +k = Z.key(c, l, v)
      +a = Short.clip(w, k)
      +q = Z.target(c, l, a, ep)
      +on = Check.usable(~V.legacy, Z.candidate(c, l, a), q)
      %Equal.sym(A.Key, Z.child_key(c, l, p), k, Z.child_exact(c, l, p)) :
        {by_key(w, c, l, ep, t, p, _) == plane(w, s, ep, t, v) : Answer}
      Equal.cong(Bool, Answer, b => hit(t, k, on, b), Check.equal(p, q), Check.raw(v, q),
        Equal.trans(Bool, Check.equal(p, q), X.equal(v, P.sparse(q)), Check.raw(v, q), Check.equal_exact(p, q),
          Equal.sym(Bool, Check.raw(v, q), X.equal(v, P.sparse(q)), Check.raw_exact(v, q))))
    case Plane.Layout{_, Plane.Grouped{_, _}}: {==}

def direct_good(+w: Nat, +s: Plane.Layout, +ep: U32, +t: T.Table, +p: P.Child,
    legal: Legal(P.position(p)), valid: Cache.Valid(w, s, ep, 0n, t)) ->
    Good(direct(w, s, ep, t, p), V.value(zero(P.position(p)))):
  +v = P.position(p)
  %Equal.sym(Answer, direct(w, s, ep, t, p), plane(w, s, ep, t, v), direct_exact(w, s, ep, t, p)) : Good(_, V.value(zero(v)))
  %Cache.plane_correct(w, s, ep, t, zero(v), valid) : Good(plane(w, s, ep, t, v), _)
  plane_exact(w, s, ep, t, v, legal)

# Promotions usually keep all four men. Read the resulting officer
# table using the fixed slots and check its decoded layout directly.
def take(w: Nat, pair: M.Pairing, owner: Bool, t: T.Table, p: P.Child, +k: A.Key) -> Answer:
  +l = {D.Layout{pair,owner,w} : D.Layout}
  +a = D.slot_address(l,k)
  +q = Edges.target(l,a)
  hit(t,k,Check.usable(~W.single,D.candidates(l,a),q),Check.equal(p,q))

def taken(+w: Nat, +a: M.Pairing, +owner: Bool, +t: T.Table, +p: P.Child, +k: A.Key) ->
    {take(w,a,owner,t,p,k) == side(w,a,owner,t,P.position(p),k) : Answer}:
  +l = {D.Layout{a,owner,w} : D.Layout}
  +i = D.slot_address(l,k)
  +q = Edges.target(l,i)
  +on = Check.usable(~W.single,D.candidates(l,i),q)
  +v = P.position(p)
  Equal.cong(Bool,Answer,b => hit(t,k,on,b),Check.equal(p,q),Check.raw(v,q),
    Equal.trans(Bool,Check.equal(p,q),X.equal(v,P.sparse(q)),Check.raw(v,q),Check.equal_exact(p,q),
      Equal.sym(Bool,Check.raw(v,q),X.equal(v,P.sparse(q)),Check.raw_exact(v,q))))

def orient(w: Nat, a: M.Pairing, t: Four.Tables, owner: Bool, p: P.Child, k: A.Key) -> Answer:
  match t owner:
    case Four.WhiteFirst{x} _: take(w,a,True{},x,p,k)
    case Four.Shared{x} _: take(w,a,owner,x,p,k)
    case Four.Both{x,_} True{}: take(w,a,True{},x,p,k)
    case Four.Both{_,x} False{}: take(w,a,False{},x,p,k)

def oriented(+w: Nat, +a: M.Pairing, +t: Four.Tables, +owner: Bool, +p: P.Child, +k: A.Key) ->
    {orient(w,a,t,owner,p,k) == select(w,a,t,owner,P.position(p),k) : Answer}:
  match t owner:
    case Four.WhiteFirst{+x} _: taken(w,a,True{},x,p,k)
    case Four.Shared{+x} _: taken(w,a,owner,x,p,k)
    case Four.Both{+x,_} True{}: taken(w,a,True{},x,p,k)
    case Four.Both{_,+x} False{}: taken(w,a,False{},x,p,k)

def positioned(+w: Nat, +a: M.Pairing, t: Four.Tables, +p: P.Child, small: Bool) -> Answer:
  match small:
    case False{}: None{}
    case True{}:
      +raw = Sparse.child_key(a,p)
      +u = F.owner(raw)
      orient(w,a,t,u,p,A.small(F.index(w,a,u,raw)))

def positioned_exact(+w: Nat, +a: M.Pairing, +t: Four.Tables, +p: P.Child, +small: Bool) ->
    {positioned(w,a,t,p,small) == pair(w,a,t,P.position(p),small) : Answer}:
  match small:
    case False{}: {==}
    case True{}:
      +raw = Sparse.child_key(a,p)
      +u = F.owner(raw)
      %Sparse.child_exact(a,p) : {positioned(w,a,t,p,small) == select(w,a,t,F.owner(_),P.position(p),A.small(F.index(w,a,F.owner(_),_))) : Answer}
      oriented(w,a,t,u,p,A.small(F.index(w,a,u,raw)))

def promoted(+w: Nat, +a: M.Pairing, +t: Four.Tables, +p: P.Child, legal: Legal(P.position(p)),
    valid: Cache.ValidEntry(Cache.Pair{w,a,t})) ->
    Good(positioned(w,a,t,p,V.legacy(Edges.count(p))), V.value(zero(P.position(p)))):
  +e = {Cache.Pair{w,a,t} : Cache.Entry}
  +q = P.position(p)
  +small = V.legacy(Edges.weight(q))
  %Cache.read_correct(e,zero(q),G.time(P.expand(q),0n),valid) :
    Good(positioned(w,a,t,p,V.legacy(Edges.count(p))),_)
  %Equal.sym(Nat,Edges.count(p),Edges.weight(q),Edges.counted(p)) :
    Good(positioned(w,a,t,p,V.legacy(_)),Cache.read(e,zero(q)))
  %Equal.sym(Answer,positioned(w,a,t,p,small),pair(w,a,t,q,small),positioned_exact(w,a,t,p,small)) :
    Good(_,Cache.read(e,zero(q)))
  read_exact(e,q,legal)

# Capturing a pawn often leaves one officer. Compare its table row
# directly against the three occupied slots before expanding the board.
def captured_row(+p: P.Child, m: Maybe<&2,Three.Entry>) -> Answer:
  match m:
    case None{}: None{}
    case Some{Three.Row{k,v}}: accept(Check.equal(p,One.target(k)),v)

def captured_exact(+p: P.Child, +m: Maybe<&2,Three.Entry>) ->
    {captured_row(p,m) == row(P.position(p),m) : Answer}:
  match m:
    case None{}: {==}
    case Some{Three.Row{+k,+v}}:
      +t = One.target(k)
      +q = P.position(p)
      Equal.cong(Bool,Answer,x => accept(x,v),Check.equal(p,t),Check.raw(q,t),
        Equal.trans(Bool,Check.equal(p,t),X.equal(q,P.sparse(t)),Check.raw(q,t),Check.equal_exact(p,t),
          Equal.sym(Bool,Check.raw(q,t),X.equal(q,P.sparse(t)),Check.raw_exact(q,t))))

def remaining(n: Nat, t: Three.Table, +p: P.Child) -> Answer:
  match n:
    case 1n: captured_row(p,Three.find(t,One.child_key(p)))
    case _: None{}

def left_exact(+n: Nat, +t: Three.Table, +p: P.Child) ->
    {remaining(n,t,p) == single(t,P.position(p),n) : Answer}:
  match n:
    case 0n: {==}
    case 1n:
      %One.child_exact(p) : {remaining(n,t,p) == row(P.position(p),Three.find(t,_)) : Answer}
      captured_exact(p,Three.find(t,One.child_key(p)))
    case 2n+_: {==}

def remaining_good(+t: Three.Table, +p: P.Child, legal: Legal(P.position(p)), valid: Cache.ValidEntry(Cache.Single{t})) ->
    Good(remaining(Edges.count(p),t,p),V.value(zero(P.position(p)))):
  +q = P.position(p)
  +e = {Cache.Single{t} : Cache.Entry}
  +n = Edges.weight(q)
  %Cache.read_correct(e,zero(q),G.time(P.expand(q),0n),valid) :
    Good(remaining(Edges.count(p),t,p),_)
  %Equal.sym(Nat,Edges.count(p),n,Edges.counted(p)) :
    Good(remaining(_,t,p),Cache.read(e,zero(q)))
  %Equal.sym(Answer,remaining(n,t,p),single(t,q,n),left_exact(n,t,p)) :
    Good(_,Cache.read(e,zero(q)))
  read_exact(e,q,legal)

def first(e: Cache.Entry, +p: P.Child) -> Answer:
  match e:
    case Cache.Single{t}: remaining(Edges.count(p),t,p)
    case Cache.Pair{w,a,t}: positioned(w,a,t,p,V.legacy(Edges.count(p)))
    case Cache.Slice{w, s, ep, t}: direct(w, s, ep, t, p)
    case Cache.ReflectedSlice{w, s, ep, t}: direct(w, s, ep, t, p)

# Preload the possible successor tables of a pawn slice. The fixed
# decoder validates the full child, so even a colliding tag is harmless.
def include(~T: Data, ~next: T -> U32 -> I.Men, b: Fixed.Slot<T>, s: U32) -> I.Men:
  match b:
    case Fixed.Empty{_}: I.Empty{}
    case Fixed.Held{n,w,k,t}:
      +a = U32.add(s,U32.from_nat(n))
      I.include(w,a,k,next(t,U32.inc(a)))

def last(v: Fixed.Slot<Nat>, s: U32) -> I.Men: include(~Nat,~(a => b => I.Empty{}),v,s)
def two_slots(v: Fixed.Slot<Fixed.Slot<Nat>>, s: U32) -> I.Men: include(~Fixed.Slot<Nat>,~last,v,s)
def three_slots(v: Fixed.Three, s: U32) -> I.Men: include(~Fixed.Slot<Fixed.Slot<Nat>>,~two_slots,v,s)

def tag(q: P.Child) -> A.Key:
  match q:
    case P.Child{Child.Inline{b},_,_,ep,_}: Cache.ordinary_key(include(~Fixed.Three,~three_slots,b,0),ep)
    case _: A.zero()

def by_tag(c: Cache.Stock, +k: A.Key, on: Bool, q: P.Child) -> Answer:
  match c on:
    case Cache.Cached{_,e,_} True{}: first(e,q)
    case Cache.Cached{_,_,+tail} False{}: by_tag(tail,k,Cache.matches(tail,k),q)
    case Cache.Stock{_,_} _: None{}

def guess(+c: Cache.Stock, +q: P.Child) -> Answer:
  +k = tag(q)
  by_tag(c,k,Cache.matches(c,k),q)

def chosen(a: Answer, c: Cache.Stock, q: P.Child) -> L.WDL:
  match a:
    case None{}: reset(c, P.position(q))
    case Some{v}: v

def trial(+c: Cache.Stock, +q: P.Child) -> L.WDL:
  chosen(guess(c,q), c, q)

def first_good(+e: Cache.Entry, +p: P.Child, legal: Legal(P.position(p)), valid: Cache.ValidEntry(e)) ->
    Good(first(e, p), V.value(zero(P.position(p)))):
  match e:
    case Cache.Single{+t}: remaining_good(t,p,legal,valid)
    case Cache.Pair{+w,+a,+t}: promoted(w,a,t,p,legal,valid)
    case Cache.Slice{+w, +s, +ep, +t}: direct_good(w, s, ep, t, p, legal, valid)
    case Cache.ReflectedSlice{+w, +s, +ep, +t}: direct_good(w, s, ep, t, p, legal, valid)

def by_tag_good(+c: Cache.Stock, +k: A.Key, +on: Bool, +q: P.Child, legal: Legal(P.position(q)), good: Cache.Sound(c)) ->
    Good(by_tag(c,k,on,q), V.value(zero(P.position(q)))):
  match c on:
    case Cache.Cached{_,+e,_} True{}:
      (valid,_) = good
      first_good(e,q,legal,valid)
    case Cache.Cached{_,_,+tail} False{}:
      (_,valid) = good
      by_tag_good(tail,k,Cache.matches(tail,k),q,legal,valid)
    case Cache.Stock{_,_} _: Unit{}

def guessed(+c: Cache.Stock, +q: P.Child, legal: Legal(P.position(q)), good: Cache.Sound(c)) ->
    Good(guess(c,q), V.value(zero(P.position(q)))):
  +k = tag(q)
  by_tag_good(c,k,Cache.matches(c,k),q,legal,good)

def chosen_exact(+a: Answer, +c: Cache.Stock, +q: P.Child, legal: Legal(P.position(q)),
    yes: Good(a, V.value(zero(P.position(q)))), good: Cache.Sound(c)) ->
    {chosen(a, c, q) == Cache.reset(c, P.expand(P.position(q))) : L.WDL}:
  match a:
    case None{}: exact(c, P.position(q), legal, good)
    case Some{+v}:
      +p = P.position(q)
      Equal.trans(L.WDL, v, V.value(zero(p)), Cache.reset(c, P.expand(p)), yes,
        Equal.sym(L.WDL, Cache.reset(c, P.expand(p)), V.value(zero(p)), Cache.reset_correct(c, P.expand(p), good)))

def trial_exact(+c: Cache.Stock, +q: P.Child, +legal: Legal(P.position(q)), +good: Cache.Sound(c)) ->
    {trial(c, q) == Cache.reset(c, P.expand(P.position(q))) : L.WDL}:
  chosen_exact(guess(c,q), c, q, legal, guessed(c,q,legal,good), good)
