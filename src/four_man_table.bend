import Base
import ./table_address.bend as Addr
import ../laws/material.bend as Material
import ./material_class.bend as M
import ../laws/move_rules.bend as C
import ../laws/laws.bend as L
import ./four_man_material.bend as A
import ./four_man_index.bend as I
import ./four_man_graph.bend as D
import ./four_man_layers.bend as B
import ./four_man_value.bend as F
import ./three_man_index.bend as Three
import ./three_man_moves_fast.bend as Fast
import ./capture_tables.bend as Lower
import ./wdl_trie.bend as T

type Tables is Data:
  WhiteFirst{table: T.Table}
  Both{white: T.Table, black: T.Table}

type Side is Data:
  Side{owner: Bool, table: T.Table}

def build(+width: Nat, +pair: A.Pairing, +cache: Lower.Cache, symmetric: Bool) -> Tables:
  match symmetric:
    case True{}: WhiteFirst{B.generate(width, D.Layout{pair, True{}, width}, cache, 100n, 0n)}
    case False{}:
      # Finish one parallel graph at a time so only its WDL table survives into the next build.
      w = B.generate(width, D.Layout{pair, True{}, width}, cache, 100n, 0n)
      Both{w, B.generate(width, D.Layout{pair, False{}, width}, cache, 100n, 0n)}

def generate(+width: Nat, +lower_width: Nat, +pair: A.Pairing) -> Tables:
  build(width, pair, Lower.generate(lower_width, pair), I.equal_split(pair))

def Good(+width: Nat, +pair: A.Pairing, tables: Tables) -> Data:
  match tables:
    case WhiteFirst{t}: D.Valid(D.Layout{pair, True{}, width}, 100n, 0n, t)
    case Both{w, b}: Sigma<&2, &2, D.Valid(D.Layout{pair, True{}, width}, 100n, 0n, w), _ => D.Valid(D.Layout{pair, False{}, width}, 100n, 0n, b)>

def built(+width: Nat, +pair: A.Pairing, +cache: Lower.Cache, +symmetric: Bool, +good: Lower.Good(cache)) ->
    Good(width, pair, build(width, pair, cache, symmetric)):
  match symmetric:
    case True{}: B.iterated(100n, 0n, width, pair, True{}, cache, good)
    case False{}: (B.iterated(100n, 0n, width, pair, True{}, cache, good), B.iterated(100n, 0n, width, pair, False{}, cache, good))

def pick(owner: Bool, w: T.Table, b: T.Table) -> Side:
  match owner:
    case True{}: Side{True{}, w}
    case False{}: Side{False{}, b}

def side(tables: Tables, owner: Bool) -> Side:
  match tables:
    case WhiteFirst{t}: Side{True{}, t}
    case Both{w, b}: pick(owner, w, b)

def Valid(+width: Nat, +pair: A.Pairing, s: Side) -> Data:
  match s:
    case Side{+owner, t}: D.Valid(D.Layout{pair, owner, width}, 100n, 0n, t)

def picked(+width: Nat, +pair: A.Pairing, +owner: Bool, +w: T.Table, +b: T.Table, good: Good(width, pair, Both{w, b})) ->
    Valid(width, pair, pick(owner, w, b)):
  match owner:
    case True{}:
      (l, _) = good
      l
    case False{}:
      (_, r) = good
      r

def selected(+width: Nat, +pair: A.Pairing, +tables: Tables, +owner: Bool, good: Good(width, pair, tables)) ->
    Valid(width, pair, side(tables, owner)):
  match tables:
    case WhiteFirst{t}: good
    case Both{+w, +b}: picked(width, pair, owner, w, b, good)

def cached(+layout: D.Layout, t: T.Table, +p: C.Position, +k: Addr.Key, on: Bool,
           same: Maybe<&2, {p == D.position(layout, D.address(layout, k), 0n) : C.Position}>) -> L.WDL:
  match on same:
    case True{} Some{_}: T.read(t, k)
    case _ _: F.value(p)

def read(+width: Nat, +pair: A.Pairing, s: Side, +p: C.Position, +k: Addr.Key) -> L.WDL:
  match s:
    case Side{+owner, t}:
      +layout = {D.Layout{pair, owner, width} : D.Layout}
      +a = D.address(layout, k)
      +decoded = D.position(layout, a, 0n)
      cached(layout, t, p, k, D.usable(layout, a, decoded), Three.same(p, decoded))

def score(+width: Nat, +pair: A.Pairing, tables: Tables, h: Nat, +p: C.Position) -> L.WDL:
  match h:
    case 0n:
      +raw = I.key(pair, p)
      read(width, pair, side(tables, I.owner(raw)), p, Addr.small(I.address(raw)))
    case 1n+_: F.value(p)

def cached_correct(+layout: D.Layout, +t: T.Table, +p: C.Position, +k: Addr.Key, +on: Bool,
    +same: Maybe<&2, {p == D.position(layout, D.address(layout, k), 0n) : C.Position}>,
    yes: {D.enabled(layout, D.address(layout, k)) == on : Bool}, zero: {C.clock(p) == 0n : Nat}, valid: D.Valid(layout, 100n, 0n, t)) ->
    {cached(layout, t, p, k, on, same) == F.value(p) : L.WDL}:
  match on same:
    case True{} Some{e}:
      +a = D.address(layout, k)
      %Equal.sym(Nat, C.clock(p), 0n, zero) : {T.read(t, k) == F.layer(Nat.sub(100n, _), p) : L.WDL}
      %Equal.sym(C.Position, p, D.position(layout, a, 0n), e) : {T.read(t, k) == F.layer(100n, _) : L.WDL}
      Equal.trans(L.WDL, T.read(t, k), D.slot(layout, 100n, 0n, a), F.layer(100n, D.position(layout, a, 0n)),
        D.lookup(layout, 100n, 0n, t, k, valid), D.active_slot(layout, a, 100n, 0n, yes))
    case True{} None{}: {==}
    case False{} _: {==}

def read_correct(+width: Nat, +pair: A.Pairing, +s: Side, +p: C.Position, +k: Addr.Key, zero: {C.clock(p) == 0n : Nat}, valid: Valid(width, pair, s)) ->
    {read(width, pair, s, p, k) == F.value(p) : L.WDL}:
  match s:
    case Side{+owner, +t}:
      +layout = {D.Layout{pair, owner, width} : D.Layout}
      +a = D.address(layout, k)
      cached_correct(layout, t, p, k, D.enabled(layout, a), Three.same(p, D.position(layout, a, 0n)), {==}, zero, valid)

def score_correct(+width: Nat, +pair: A.Pairing, +tables: Tables, +h: Nat, +p: C.Position, clock: {C.clock(p) == h : Nat}, good: Good(width, pair, tables)) ->
    {score(width, pair, tables, h, p) == F.value(p) : L.WDL}:
  match h:
    case 0n:
      +raw = I.key(pair, p)
      read_correct(width, pair, side(tables, I.owner(raw)), p, Addr.small(I.address(raw)), clock, selected(width, pair, tables, I.owner(raw), good))
    case 1n+_: {==}

def admissible(+b: C.Board, w: Bool) -> Bool:
  Nat.is_eq(List.length(&2, C.Cell, b), 64n) && Nat.is_eq(Material.king_count(True{}, b), 1n) && Nat.is_eq(Material.king_count(False{}, b), 1n) &&
    Material.pawn_ranks(b, 0) && Fast.safe(64n, b, Bool.not(w))

def admitted(+b: C.Board, +w: Bool, yes: {Material.admissible(b, w) == True{} : Bool}) -> {admissible(b, w) == True{} : Bool}:
  %Equal.sym(Bool, Fast.safe(64n, b, Bool.not(w)), C.king_safe(64n, b, Bool.not(w)), Fast.safe_exact(64n, b, Bool.not(w))) :
    {Nat.is_eq(List.length(&2, C.Cell, b), 64n) && Nat.is_eq(Material.king_count(True{}, b), 1n) && Nat.is_eq(Material.king_count(False{}, b), 1n) && Material.pawn_ranks(b, 0) && _ == True{} : Bool}
  yes

def valid_board(valid: @+board:C.Board -> Bool -> Bool, p: C.Position) -> Bool:
  match p:
    case C.Pos{board, w, _, _, _}: valid(board, w)

def matches(material: M.Class, valid: @+board:C.Board -> Bool -> Bool, +p: C.Position) -> Bool:
  A.same(M.canonical(M.of_position(p)), material) && valid_board(valid, p)

def belongs(pair: A.Pairing, valid: @+board:C.Board -> Bool -> Bool, p: C.Position) -> Bool:
  matches(A.material(pair), valid, p)

def matched_on(+material: M.Class, +b: C.Board, +ok: Bool,
               cls: {M.class_of(b) == material : M.Class}, valid: {ok == True{} : Bool}) ->
    {A.same(M.class_of(b), material) && ok == True{} : Bool}:
  %Equal.sym(M.Class, M.class_of(b), material, cls) : {A.same(_, material) && ok == True{} : Bool}
  %Equal.sym(Bool, A.same(material, material), True{}, A.reflexive(material)) : {_ && ok == True{} : Bool}
  valid

def member_on(+pair: A.Pairing, valid: @+board:C.Board -> Bool -> Bool, +b: C.Board, +w: Bool, +r: U32, +ep: U32, +h: Nat,
              cls: {M.class_of(b) == A.material(pair) : M.Class}, admitted: {valid(b, w) == True{} : Bool}) ->
    {belongs(pair, valid, C.Pos{b, w, r, ep, h}) == True{} : Bool}:
  matched_on(A.material(pair), b, valid(b, w), cls, admitted)

def class_member(+material: M.Class, +p: C.Position, root: A.Playable(material, p)) -> {matches(material, admissible, p) == True{} : Bool}:
  match p:
    case C.Pos{+b, +w, _, _, _}:
      (cls, ok) = root
      matched_on(material, b, admissible(b, w), cls, admitted(b, w, ok))

def member(+pair: A.Pairing, +p: C.Position, root: A.Playable(A.material(pair), p)) -> {belongs(pair, admissible, p) == True{} : Bool}:
  class_member(A.material(pair), p, root)

def answer(inside: Bool, +width: Nat, +pair: A.Pairing, tables: Tables, +p: C.Position) -> Maybe<L.WDL>:
  match inside:
    case False{}: None{}
    case True{}: Some{score(width, pair, tables, C.clock(p), p)}

def probe(+width: Nat, +pair: A.Pairing, tables: Tables, +p: C.Position) -> Maybe<L.WDL>:
  answer(belongs(pair, admissible, p), width, pair, tables, p)

def valid_probe(+width: Nat, +pair: A.Pairing, +tables: Tables, +p: C.Position, good: Good(width, pair, tables), root: A.Playable(A.material(pair), p)) ->
    {probe(width, pair, tables, p) == Some{F.value(p)} : Maybe<L.WDL>}:
  %Equal.sym(Bool, belongs(pair, admissible, p), True{}, member(pair, p, root)) : {answer(_, width, pair, tables, p) == Some{F.value(p)} : Maybe<L.WDL>}
  Equal.cong(L.WDL, Maybe<L.WDL>, v => Some{v}, score(width, pair, tables, C.clock(p), p), F.value(p), score_correct(width, pair, tables, C.clock(p), p, {==}, good))

def correct(+width: Nat, +lower_width: Nat, +pair: A.Pairing, +p: C.Position, root: A.Playable(A.material(pair), p)) ->
    {probe(width, pair, generate(width, lower_width, pair), p) == Some{F.value(p)} : Maybe<L.WDL>}:
  +cache = Lower.generate(lower_width, pair)
  valid_probe(width, pair, build(width, pair, cache, I.equal_split(pair)), p,
    built(width, pair, cache, I.equal_split(pair), Lower.generated(lower_width, pair)), root)
