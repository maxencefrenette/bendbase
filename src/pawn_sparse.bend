import Base
import ../laws/move_rules.bend as C
import ./sparse_moves.bend as P
import ./sparse_board.bend as B
import ./occupied_squares.bend as S
import ./four_man_sparse_index.bend as Sparse
import ./four_man_sparse_edges.bend as Edges
import ./four_man_graph.bend as Four
import ./four_man_index.bend as F
import ./four_man_material.bend as M
import ./three_man_index.bend as I
import ./three_man_graph.bend as G
import ./pawn_index.bend as Pawns
import ./pawn_graph.bend as D
import ./pawn_cache.bend as Cache
import ./pawn_value.bend as V
import ./table_address.bend as A
import ./table_layout.bend as Plane
import ./wdl_trie.bend as T
import ./castling.bend as Castle

def kings(+k: U32) -> B.Board:
  B.put(B.put(B.EmptyRun{64n, B.End{}}, F.square(k, 1n), C.Man{True{}, C.King{}}), F.square(k, 7n), C.Man{False{}, C.King{}})

def kings_exact(+k: U32) -> {B.expand(kings(k)) == Pawns.kings(k) : C.Board}:
  +base = {B.EmptyRun{64n, B.End{}} : B.Board}
  +w = F.square(k, 1n)
  +b = F.square(k, 7n)
  +wk = {C.Man{True{}, C.King{}} : C.Cell}
  +bk = {C.Man{False{}, C.King{}} : C.Cell}
  %B.put_exact(base, w, wk) : {B.expand(kings(k)) == C.put(_, b, bk) : C.Board}
  B.put_exact(B.put(base, w, wk), b, bk)

def extras(s: Pawns.Layout, t: B.Board, k: U32) -> B.Board:
  match s:
    case Pawns.Solo{w, a}: B.put(t, a, C.Man{w, C.Pawn{}})
    case Pawns.WithPiece{w, a, v, x}: B.put(B.put(t, a, C.Man{w, C.Pawn{}}), F.square(k, 13n), C.Man{v, M.kind(x)})
    case Pawns.WithPawn{w, a, v, b}: B.put(B.put(t, a, C.Man{w, C.Pawn{}}), b, C.Man{v, C.Pawn{}})

def add_two(+t: B.Board, +a: U32, +x: C.Cell, +b: U32, +y: C.Cell) ->
    {B.expand(B.put(B.put(t, a, x), b, y)) == C.put(C.put(B.expand(t), a, x), b, y) : C.Board}:
  %B.put_exact(t, a, x) : {B.expand(B.put(B.put(t, a, x), b, y)) == C.put(_, b, y) : C.Board}
  B.put_exact(B.put(t, a, x), b, y)

def extras_exact(+s: Pawns.Layout, +t: B.Board, +k: U32) -> {B.expand(extras(s, t, k)) == Pawns.extras(s, B.expand(t), k) : C.Board}:
  match s:
    case Pawns.Solo{+w, +a}: B.put_exact(t, a, C.Man{w, C.Pawn{}})
    case Pawns.WithPiece{+w, +a, +v, +x}: add_two(t, a, C.Man{w, C.Pawn{}}, F.square(k, 13n), C.Man{v, M.kind(x)})
    case Pawns.WithPawn{+w, +a, +v, +b}: add_two(t, a, C.Man{w, C.Pawn{}}, b, C.Man{v, C.Pawn{}})

def layout(castle: Bool, s: Pawns.Layout) -> Plane.Layout: Plane.Layout{castle, Plane.FixedPawns{s}}

def position(+castle: Bool, +s: Pawns.Layout, +k: A.Key, ep: U32) -> P.Position:
  +l = layout(castle, s)
  +b = A.low(Plane.board_key(l, k))
  P.Pos{extras(s, kings(b), b), I.bit(b, 1), Plane.rights(l, k), ep, 0n}

def decoded(+castle: Bool, +s: Pawns.Layout, +k: A.Key, +ep: U32) ->
    {P.expand(position(castle, s, k, ep)) == Plane.position(layout(castle, s), k, ep, 0n) : C.Position}:
  +l = layout(castle, s)
  +b = A.low(Plane.board_key(l, k))
  +r = Plane.rights(l, k)
  %kings_exact(b) : {P.expand(position(castle, s, k, ep)) == C.Pos{Pawns.extras(s, _, b), I.bit(b, 1), r, ep, 0n} : C.Position}
  Equal.cong(C.Board, C.Position, t => C.Pos{t, I.bit(b, 1), r, ep, 0n}, B.expand(extras(s, kings(b), b)), Pawns.extras(s, B.expand(kings(b)), b), extras_exact(s, kings(b), b))

def squares(t: B.Board, +s: U32) -> U32:
  match t:
    case B.End{}: 0
    case B.EmptyRun{n, rest}: squares(rest, S.offset(n, s))
    case B.Occupied{w, k, rest}: U32.or(I.piece_bits(C.Man{w, k}, s), squares(rest, U32.inc(s)))

def zero_bits(+n: Nat, +word: Word(n)) -> {Word.or(n, Word.zero(n), word) == word : Word(n)}:
  match n:
    case 0n:
      match word:
        case WNil{}: {==}
    case 1n++j:
      match word:
        case WCon{+b, +tail}: Equal.cong(Word(j), Word(1n+j), t => WCon{b, t}, Word.or(j, Word.zero(j), tail), tail, zero_bits(j, tail))

def or_zero(+v: U32) -> {U32.or(0, v) == v : U32}:
  match v:
    case U32{+x}: Equal.cong(Word(32n), U32, w => U32{w}, Word.or(32n, Word.zero(32n), x), x, zero_bits(32n, x))

def empty_squares(+n: Nat, +s: U32, +t: C.Board) -> {I.squares(t, S.offset(n, s)) == I.squares(B.blanks(n, t), s) : U32}:
  match n:
    case 0n: {==}
    case 1n++j:
      %Equal.sym(U32, U32.or(0, I.squares(B.blanks(j, t), U32.inc(s))), I.squares(B.blanks(j, t), U32.inc(s)), or_zero(I.squares(B.blanks(j, t), U32.inc(s)))) : {I.squares(t, S.offset(j, U32.inc(s))) == _ : U32}
      empty_squares(j, U32.inc(s), t)

def squares_exact(+t: B.Board, +s: U32) -> {squares(t, s) == I.squares(B.expand(t), s) : U32}:
  match t:
    case B.End{}: {==}
    case B.EmptyRun{+n, +rest}:
      Equal.trans(U32, squares(rest, S.offset(n, s)), I.squares(B.expand(rest), S.offset(n, s)), I.squares(B.expand(t), s), squares_exact(rest, S.offset(n, s)), empty_squares(n, s, B.expand(rest)))
    case B.Occupied{+w, +k, +rest}:
      Equal.cong(U32, U32, v => U32.or(I.piece_bits(C.Man{w, k}, s), v), squares(rest, U32.inc(s)), I.squares(B.expand(rest), U32.inc(s)), squares_exact(rest, U32.inc(s)))

def mobile(+p: P.Position) -> U32:
  match p:
    case P.Pos{b, w, _, _, _}: U32.or(U32.shl(U32.and(squares(b, 0), 262143)), C.choose(w, 1, 0))

def mobile_exact(+p: P.Position) -> {mobile(p) == Pawns.mobile(P.expand(p)) : U32}:
  match p:
    case P.Pos{+b, +w, _, _, _}: Equal.cong(U32, U32, v => U32.or(U32.shl(U32.and(v, 262143)), C.choose(w, 1, 0)), squares(b, 0), I.squares(B.expand(b), 0), squares_exact(b, 0))

def rights(p: P.Position) -> U32:
  match p:
    case P.Pos{_, _, r, _, _}: r

def rights_exact(+p: P.Position) -> {rights(p) == Castle.rights(P.expand(p)) : U32}:
  match p:
    case P.Pos{_, _, _, _, _}: {==}

def key(castle: Bool, s: Pawns.Layout, +p: P.Position) -> A.Key:
  Plane.fixed_key(castle, s, mobile(p), rights(p))

def key_exact(+castle: Bool, +s: Pawns.Layout, +p: P.Position) -> {key(castle, s, p) == Plane.key(layout(castle, s), P.expand(p)) : A.Key}:
  %rights_exact(p) : {key(castle, s, p) == Plane.fixed_key(castle, s, Pawns.mobile(P.expand(p)), _) : A.Key}
  Equal.cong(U32, A.Key, v => Plane.fixed_key(castle, s, v, rights(p)), mobile(p), Pawns.mobile(P.expand(p)), mobile_exact(p))

def allowed(+s: Plane.Layout, +k: A.Key, p: P.Position) -> Bool:
  match p:
    case P.Pos{+b, _, +r, _, _}: (Plane.distinct(s, Plane.board_key(s, k)) && Sparse.castle(U32.is_eq(r, 0), r, b)) && Bool.not(V.legacy(Sparse.weight(b)))

def allowed_exact(+s: Plane.Layout, +k: A.Key, +p: P.Position) -> {allowed(s, k, p) == Plane.allowed(s, k, P.expand(p)) : Bool}:
  match p:
    case P.Pos{+b, _, +r, _, _}:
      %Sparse.weight_exact(b) : {allowed(s, k, p) == (Plane.distinct(s, Plane.board_key(s, k)) && Castle.on_board(r, B.expand(b))) && Bool.not(V.legacy(_)) : Bool}
      %Sparse.castle_exact(U32.is_eq(r, 0), r, b, {==}) : {allowed(s, k, p) == (Plane.distinct(s, Plane.board_key(s, k)) && _) && Bool.not(V.legacy(Sparse.weight(b))) : Bool}
      {==}

def usable_exact(+s: Plane.Layout, +k: A.Key, +on: Bool, q: @u:Unit -> P.Position) ->
    {Four.gate(on, u => allowed(s, k, q(Unit{}))) == Four.gate(on, u => Plane.allowed(s, k, P.expand(q(Unit{})))) : Bool}:
  match on:
    case False{}: {==}
    case True{}: allowed_exact(s, k, q(Unit{}))

def enabled(+castle: Bool, +s: Pawns.Layout, +k: A.Key) -> Bool:
  +l = layout(castle, s)
  Four.gate(Plane.candidate(l, k), u => allowed(l, k, position(castle, s, k, 64)))

def enabled_exact(+castle: Bool, +s: Pawns.Layout, +k: A.Key) -> {enabled(castle, s, k) == Plane.enabled(layout(castle, s), k) : Bool}:
  +l = layout(castle, s)
  %decoded(castle, s, k, 64) : {enabled(castle, s, k) == Four.gate(Plane.candidate(l, k), u => Plane.allowed(l, k, _)) : Bool}
  usable_exact(l, k, Plane.candidate(l, k), u => position(castle, s, k, 64))

def quiet_exact(+p: P.Position, +k: A.Key, +on: Bool, +same: Bool, +t: Four.Edges) ->
    {Edges.quiet(p, k, on, same, t) == D.quiet(P.expand(p), k, on, same, t) : Four.Edges}:
  match on same:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} _: {==}

def indexed(+castle: Bool, +s: Pawns.Layout, +p: P.Position, k: A.Key, +a: A.Key, t: Four.Edges) -> Four.Edges:
  +q = position(castle, s, a, 64)
  +l = layout(castle, s)
  Edges.quiet(p, k, Four.gate(Plane.candidate(l, a), u => allowed(l, a, q)), Edges.equal(p, q), t)

def indexed_exact(+castle: Bool, +s: Pawns.Layout, +p: P.Position, +k: A.Key, +a: A.Key, +t: Four.Edges) ->
    {indexed(castle, s, p, k, a, t) == D.quiet(P.expand(p), k, Plane.enabled(layout(castle, s), a), I.same_position(G.clocked(P.expand(p), 0n), Plane.position(layout(castle, s), a, 64, 0n)), t) : Four.Edges}:
  +l = layout(castle, s)
  +q = position(castle, s, a, 64)
  +on = Four.gate(Plane.candidate(l, a), u => allowed(l, a, q))
  %decoded(castle, s, a, 64) : {indexed(castle, s, p, k, a, t) == D.quiet(P.expand(p), k, Four.gate(Plane.candidate(l, a), u => Plane.allowed(l, a, _)), I.same_position(G.clocked(P.expand(p), 0n), _), t) : Four.Edges}
  %usable_exact(l, a, Plane.candidate(l, a), u => q) : {indexed(castle, s, p, k, a, t) == D.quiet(P.expand(p), k, _, I.same_position(G.clocked(P.expand(p), 0n), P.expand(q)), t) : Four.Edges}
  %Edges.equal_exact(p, q) : {indexed(castle, s, p, k, a, t) == D.quiet(P.expand(p), k, on, _, t) : Four.Edges}
  quiet_exact(p, k, on, Edges.equal(p, q), t)

def edge(+width: Nat, +castle: Bool, +s: Pawns.Layout, cache: Cache.Stock, row: P.Row, t: Four.Edges) -> Four.Edges:
  match row:
    case P.Played{_, p, True{}}: Four.Fixed{Cache.reset(cache, P.expand(p)), t}
    case P.Played{_, +p, False{}}:
      +k = key(castle, s, p)
      indexed(castle, s, p, k, T.address(width, A.one(), A.zero(), k), t)

def edges(+width: Nat, +castle: Bool, +s: Pawns.Layout, +cache: Cache.Stock, xs: P.Rows) -> Four.Edges:
  match xs:
    case Nil{}: Four.End{}
    case x <> rest: edge(width, castle, s, cache, x, edges(width, castle, s, cache, rest))

def exact(+width: Nat, +castle: Bool, +s: Pawns.Layout, +cache: Cache.Stock, +xs: P.Rows) ->
    {edges(width, castle, s, cache, xs) == D.edges(width, layout(castle, s), cache, P.dense(xs)) : Four.Edges}:
  match xs:
    case Nil{}: {==}
    case P.Played{_, +p, True{}} <> +rest:
      Equal.cong(Four.Edges, Four.Edges, t => Four.Fixed{Cache.reset(cache, P.expand(p)), t}, edges(width, castle, s, cache, rest), D.edges(width, layout(castle, s), cache, P.dense(rest)), exact(width, castle, s, cache, rest))
    case P.Played{_, +p, False{}} <> +rest:
      +q = P.expand(p)
      +l = layout(castle, s)
      +k = key(castle, s, p)
      +a = T.address(width, A.one(), A.zero(), k)
      +t = edges(width, castle, s, cache, rest)
      %key_exact(castle, s, p) : {edges(width, castle, s, cache, xs) == D.quiet(q, _, Plane.enabled(l, T.address(width, A.one(), A.zero(), _)), I.same_position(G.clocked(q, 0n), Plane.position(l, T.address(width, A.one(), A.zero(), _), 64, 0n)), D.edges(width, l, cache, P.dense(rest))) : Four.Edges}
      %exact(width, castle, s, cache, rest) : {edges(width, castle, s, cache, xs) == D.quiet(q, k, Plane.enabled(l, a), I.same_position(G.clocked(q, 0n), Plane.position(l, a, 64, 0n)), _) : Four.Edges}
      indexed_exact(castle, s, p, k, a, t)
