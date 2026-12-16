# Link the material-specific generators and prove the common WDL laws.
import Base
import ./wave_single.bend as One
import ../laws/move_rules.bend as C
import ../laws/laws.bend as Laws
import ../laws/material.bend as Material
import ./material_class.bend as M
import ./kvk_table.bend as Table
import ./bare_board.bend as B
import ./kvk_move.bend as Move
import ./move_exact.bend as E
import ./king_safety.bend as K
import ./three_man_move.bend as QM
import ./three_man_value.bend as V
import ./three_man_table.bend as QT
import ./three_man_layers.bend as Layers
import ./three_man_index.bend as I
import ./three_man_moves_fast.bend as Fast
import ./four_man_material.bend as A
import ./material_family.bend as Family
import ./four_man_table.bend as FT
import ./five_man_table.bend as Grouped
import ./four_man_value.bend as F
import ./material_weight.bend as W
import ./pawnless_moves.bend as P
import ./pawn_value.bend as PV
import ./pawn_table.bend as PT
import ./pawn_cache.bend as PC
import ./castling.bend as Castle

# Removing an initial segment of the caller's move list preserves the
# reference guarantees for all matching entries in the remaining segment.
def prepend(prefix: List<&2, C.MoveResult>, xs: List<&2, C.MoveResult>) -> List<&2, C.MoveResult>:
  match prefix:
    case Nil{}: xs
    case head <> tail: prepend(tail, head <> xs)

def drop_one(+h: Nat, +step: C.MoveResult, +xs: List<&2, C.MoveResult>, +keep: Bool,
             all: Move.GoodList(h, List.filter.put(C.MoveResult, step, xs, keep))) -> Move.GoodList(h, xs):
  match keep:
    case False{}: all
    case True{}:
      (one, rest) = all
      rest

def drop_prefix(+h: Nat, +m: C.Move, +prefix: List<&2, C.MoveResult>, +xs: List<&2, C.MoveResult>,
                all: Move.GoodList(h, Laws.for_move(m, prepend(prefix, xs)))) -> Move.GoodList(h, Laws.for_move(m, xs)):
  match prefix:
    case Nil{}: all
    case +head <> +tail:
      drop_one(h, head, Laws.for_move(m, xs), C.same(m, Laws.move_of(head)), drop_prefix(h, m, tail, head <> xs, all))

def bit_self(+x: Bool) -> {Bool.cmp(x, x) == EQ{} : Cmp}:
  match x:
    case True{}: {==}
    case False{}: {==}

def word_self(+n: Nat, +x: Word(n)) -> {Word.cmp(n, x, x) == EQ{} : Cmp}:
  match n:
    case 0n: {==}
    case 1n++p:
      match x:
        case WCon{+b, +t}:
          %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, word_self(p, t)) : {Word.cmp.fin(b, b, _) == EQ{} : Cmp}
          bit_self(b)

def eq_self(+x: U32) -> {U32.is_eq(x, x) == True{} : Bool}:
  match x:
    case U32{+w}:
      %Equal.sym(Cmp, Word.cmp(32n, w, w), EQ{}, word_self(32n, w)) : {Cmp.is_eq(_) == True{} : Bool}
      {==}

def same_move(+m: C.Move) -> {C.same(m, m) == True{} : Bool}:
  match m:
    case C.Step{+a, +b, +promo}:
      B.both_true(U32.is_eq(a, a) && U32.is_eq(b, b), U32.is_eq(promo, promo),
        B.both_true(U32.is_eq(a, a), U32.is_eq(b, b), eq_self(a), eq_self(b)), eq_self(promo))

def kept(+h: Nat, +head: C.MoveResult, +tail: List<&2, C.MoveResult>, +keep: Bool, yes: {keep == True{} : Bool},
         all: Move.GoodList(h, List.filter.put(C.MoveResult, head, Laws.for_move(Laws.move_of(head), tail), keep))) ->
    Move.GoodList(h, head <> Laws.for_move(Laws.move_of(head), tail)):
  %yes : Move.GoodList(h, List.filter.put(C.MoveResult, head, Laws.for_move(Laws.move_of(head), tail), _))
  all

def as_pair(+h: Nat, +head: C.MoveResult, +tail: List<&2, C.MoveResult>, both: Move.GoodList(h, head <> tail)) ->
    Move.Good(h, head) & Move.GoodList(h, tail):
  (first, rest) = both
  (first, rest)

def first_good(+h: Nat, +head: C.MoveResult, +tail: List<&2, C.MoveResult>,
               all: Move.GoodList(h, Laws.for_move(Laws.move_of(head), head <> tail))) -> Move.Good(h, head):
  Pair.fst(Move.Good(h, head), Move.GoodList(h, Laws.for_move(Laws.move_of(head), tail)), as_pair(h, head, Laws.for_move(Laws.move_of(head), tail), kept(h, head, tail, C.same(Laws.move_of(head), Laws.move_of(head)), same_move(Laws.move_of(head)), all)))

def transport(+h: Nat, +xs: List<&2, C.MoveResult>, +ys: List<&2, C.MoveResult>, eq: {xs == ys : List<&2, C.MoveResult>},
              all: Move.GoodList(h, ys)) -> Move.GoodList(h, xs):
  %Equal.sym(List<&2, C.MoveResult>, xs, ys, eq) : Move.GoodList(h, _)
  all

def good_suffix(~moves: C.Position -> List<&2, C.MoveResult>,
                ~exact: @p:C.Position -> @m:C.Move -> {Laws.for_move(m, moves(p)) == C.reference(p, m) : List<&2, C.MoveResult>},
                +xs: List<&2, C.MoveResult>, +prefix: List<&2, C.MoveResult>, +p: C.Position,
                +inv: Move.Invariant(p), +covered: {prepend(prefix, xs) == moves(p) : List<&2, C.MoveResult>}) -> Move.GoodList(C.clock(p), xs):
  match xs:
    case Nil{}: Unit{}
    case +x <> +tail:
      +m = Laws.move_of(x)
      eq = Equal.trans(List<&2, C.MoveResult>, Laws.for_move(m, prepend(prefix, x <> tail)), Laws.for_move(m, moves(p)), C.reference(p, m),
        Equal.cong(List<&2, C.MoveResult>, List<&2, C.MoveResult>, ys => Laws.for_move(m, ys), prepend(prefix, x <> tail), moves(p), covered),
        exact(p, m))
      good = transport(C.clock(p), Laws.for_move(m, prepend(prefix, x <> tail)), C.reference(p, m), eq, Move.reference_good(p, m, inv))
      (first_good(C.clock(p), x, tail, drop_prefix(C.clock(p), m, prefix, x <> tail, good)),
       good_suffix(~moves, ~exact, tail, x <> prefix, p, inv, covered))

# Arithmetic of remaining quiet plies, including roots beyond the cutoff.
def succ_zero(+p: Nat, eq: {1n+p == 0n : Nat}) -> Empty:
  %eq : B.Positive(_)
  Unit{}

def pred(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: p

def sub_zero(+n: Nat) -> {Nat.sub(n, 0n) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def budget_step(+limit: Nat, +h: Nat, +f: Nat, +eq: {Nat.sub(limit, h) == 1n+f : Nat}) ->
    {Nat.is_lt(h, limit) == True{} : Bool} & {Nat.sub(limit, 1n+h) == f : Nat}:
  match limit h:
    case 0n _: Empty.absurd({Nat.is_lt(h, 0n) == True{} : Bool} & {Nat.sub(0n, 1n+h) == f : Nat},
      succ_zero(f, Equal.sym(Nat, 0n, 1n+f, eq)))
    case 1n++l 0n: ({==}, Equal.trans(Nat, Nat.sub(l, 0n), l, f, sub_zero(l), Equal.cong(Nat, Nat, pred, 1n+l, 1n+f, eq)))
    case 1n++l 1n++p: budget_step(l, p, f, eq)

def positions(xs: List<&2, C.MoveResult>) -> List<&2, C.Position>:
  match xs:
    case Nil{}: []
    case head <> tail: Laws.child(head) <> positions(tail)

def Drawn(~score: C.Position -> Laws.WDL, ps: List<&2, C.Position>) -> Data:
  match ps:
    case Nil{}: Unit
    case p <> tail: Sigma<&2, &2, {score(p) == Laws.Draw{} : Laws.WDL}, _ => Drawn(~score, tail)>

def combine(+acc: Laws.WDL, +v: Laws.WDL, eq: {acc == Laws.Draw{} : Laws.WDL}, one: {v == Laws.Draw{} : Laws.WDL}) ->
    {Laws.better(acc, Laws.flip(v)) == Laws.Draw{} : Laws.WDL}:
  %Equal.sym(Laws.WDL, acc, Laws.Draw{}, eq) : {Laws.better(_, Laws.flip(v)) == Laws.Draw{} : Laws.WDL}
  %Equal.sym(Laws.WDL, v, Laws.Draw{}, one) : {Laws.better(Laws.Draw{}, Laws.flip(_)) == Laws.Draw{} : Laws.WDL}
  {==}

def folded(~score: C.Position -> Laws.WDL, +xs: List<&2, C.MoveResult>, +acc: Laws.WDL,
           eq: {acc == Laws.Draw{} : Laws.WDL}, drawn: Drawn(~score, positions(xs))) ->
    {List.foldl(~&2, ~C.MoveResult, ~Laws.WDL, ~v => m => Laws.better(v, Laws.flip(score(Laws.child(m)))), xs, acc) == Laws.Draw{} : Laws.WDL}:
  match xs:
    case Nil{}: eq
    case +head <> +tail:
      (one, rest) = drawn
      folded(~score, tail, Laws.better(acc, Laws.flip(score(Laws.child(head)))), combine(acc, score(Laws.child(head)), eq, one), rest)

def no_check(+p: C.Position, inv: Move.Invariant(p)) -> {Laws.in_check(p) == False{} : Bool}:
  match p:
    case C.Pos{+board, +w, _, _, _}:
      (bare, safe) = inv
      %Equal.sym(Bool, C.king_safe(64n, board, w), True{}, B.safe_scan(64n, B.indices(64n), board, w, bare, safe)) :
        {Bool.not(_) == False{} : Bool}
      {==}

def playable_invariant(+p: C.Position, playable: A.Playable(B.material(), p)) -> Move.Invariant(p):
  match p:
    case C.Pos{+board, +w, _, _, _}:
      (material, admissible) = playable
      (B.from_class(board, material), K.and_right(
        Nat.is_eq(List.length(&2, C.Cell, board), 64n) &&
        Nat.is_eq(Material.king_count(True{}, board), 1n) && Nat.is_eq(Material.king_count(False{}, board), 1n) &&
        Material.pawn_ranks(board, 0),
        C.king_safe(64n, board, Bool.not(w)), admissible))

type Tablebase is Data:
  Outside{}
  Kings{table: Table.Table}
  ThreeMan{piece: A.Piece, table: Layers.Table}
  FourMan{width: Nat, pair: A.Pairing, tables: FT.Tables}
  PawnTable{pair: A.PawnEnding, tables: PC.Book}
  GroupedTable{material: M.Class, tables: PC.Book}

type Generated is Data:
  Generated{castling: Bool, table: Tablebase}

def Laws.Table():
  Generated

def build(width: Nat, make: @+prefix:U32 -> Layers.Table, four: @+pair:A.Pairing -> FT.Tables, pawn: @+pair:A.PawnEnding -> PC.Book, material: A.Family) -> Tablebase:
  match material:
    case A.Kings{}: Kings{Table.generate()}
    case A.Three{+piece}: ThreeMan{piece, make(I.prefix(piece))}
    case A.Four{+pair}: FourMan{width, pair, four(pair)}
    case A.Pawns{+pair}: PawnTable{pair, pawn(pair)}

# Compact four-man rook tables include rights-bearing positions. Their
# captures need the complete three-man rook table in either castling kind.
def capture_width(family: A.Family, requested: Nat) -> Nat:
  match family:
    case A.Four{pair}: Bool.pick(Nat, A.has_rook(pair), 24n, requested)
    case A.Pawns{A.Allied{_}}: 24n
    case A.Pawns{A.Opposed{_}}: 24n
    case _: requested

def generate(+castling: Bool, +material: A.Family) -> Tablebase:
  +three = Castle.width(castling, 20n)
  +four = {25n : Nat}
  +lower = capture_width(material, three)
  build(four, One.generate(three), FT.generate(four, lower), PT.generate(castling, Castle.width(castling, 19n), four, lower), material)

def generate_grouped(make: @+c:M.Class -> PC.Book, material: M.Class, supported: Bool) -> Tablebase:
  match supported:
    case True{}:
      +c = M.canonical(material)
      GroupedTable{c, make(c)}
    case False{}: Outside{}

def generate_class(+castling: Bool, +material: M.Class, small: Bool) -> Tablebase:
  match small:
    case True{}: generate(castling, Family.family(material))
    case False{}: generate_grouped(Grouped.full(castling), material, M.supported(material))

def Laws.generate(kind):
  match kind:
    case Laws.TableKind{+castling, white, black}:
      +m = {M.Versus{white, black} : M.Class}
      Generated{castling, generate_class(castling, m, Family.small_size(M.piece_count(m)))}

def as_wdl(a: Table.Answer) -> Maybe<Laws.WDL>:
  match a:
    case Table.Draw{}: Some{Laws.Draw{}}
    case Table.Outside{}: None{}

def probe_material(t: Tablebase, p: C.Position) -> Maybe<Laws.WDL>:
  match t:
    case Outside{}: None{}
    case Kings{table}: as_wdl(Table.probe(table, p))
    case ThreeMan{piece, table}: QT.probe(piece, table, p)
    case FourMan{width, pair, tables}: FT.probe(width, pair, tables, p)
    case PawnTable{pair, tables}: PT.probe(pair, tables, p)
    case GroupedTable{material, tables}: Grouped.probe(material, tables, p)

def probe_castling(castling: Bool, rights: Bool, table: Tablebase, p: C.Position) -> Maybe<Laws.WDL>:
  match castling rights:
    case False{} False{}: probe_material(table, p)
    case True{} True{}: probe_material(table, p)
    case _ _: None{}

def Laws.probe(t, p):
  match t:
    case Generated{castling, table}:
      +pos = {p : C.Position}
      probe_castling(castling, Laws.has_castling_rights(pos), table, pos)

def covered(+c: M.Class, eq: {c == B.material() : M.Class}) -> {Table.covers(c) == True{} : Bool}:
  %Equal.sym(M.Class, c, B.material(), eq) : {Table.covers(_) == True{} : Bool}
  {==}

def hit(+ok: Bool, yes: {ok == True{} : Bool}) -> {as_wdl(Table.answer(ok)) == Some{Laws.Draw{}} : Maybe<Laws.WDL>}:
  %Equal.sym(Bool, ok, True{}, yes) : {as_wdl(Table.answer(_)) == Some{Laws.Draw{}} : Maybe<Laws.WDL>}
  {==}

# A bare-kings table contains every admissible board in its material class.
def member_on(valid: @+board:C.Board -> Bool -> Bool, +board: C.Board, +w: Bool, +rights: U32, +ep: U32, +clock: Nat,
              material: {M.class_of(board) == B.material() : M.Class}, admitted: {valid(board, w) == True{} : Bool}) ->
    {Table.belongs(valid, C.Pos{board, w, rights, ep, clock}) == True{} : Bool}:
  B.both_true(Table.covers(M.class_of(board)), valid(board, w), covered(M.class_of(board), material), admitted)

def member_at(+p: C.Position, root: A.Playable(B.material(), p)) -> {Table.belongs(Material.admissible, p) == True{} : Bool}:
  match p:
    case C.Pos{+board, +white, +rights, +ep, +clock}:
      (material, admissible) = root
      member_on(Material.admissible, board, white, rights, ep, clock, material, admissible)

def probe_member(+p: C.Position, root: A.Playable(B.material(), p)) ->
    {probe_material(Kings{Table.generate()}, p) == Some{Laws.Draw{}} : Maybe<Laws.WDL>}:
  hit(Table.belongs(Material.admissible, p), member_at(p, root))

def probe_value(~score: C.Position -> Laws.WDL, +p: C.Position,
               hit: {probe_material(Kings{Table.generate()}, p) == Some{Laws.Draw{}} : Maybe<Laws.WDL>},
               draw: {score(p) == Laws.Draw{} : Laws.WDL}) ->
    {probe_material(Kings{Table.generate()}, p) == Some{score(p)} : Maybe<Laws.WDL>}:
  %Equal.sym(Laws.WDL, score(p), Laws.Draw{}, draw) : {probe_material(Kings{Table.generate()}, p) == Some{_} : Maybe<Laws.WDL>}
  hit

def Laws.moves(p):
  V.moves(p)

def Laws.value(p):
  PV.value(p)

def cutoff_value(+c: Cmp, mate: Bool, limit: {Cmp.is_ge(c) == True{} : Bool}) ->
    {V.terminal_value(Cmp.is_lt(c), mate) == Laws.Draw{} : Laws.WDL}:
  match c:
    case LT{}: Empty.absurd({V.terminal_value(True{}, mate) == Laws.Draw{} : Laws.WDL}, Move.absurd_bool(limit))
    case EQ{}: {==}
    case GT{}: {==}

def no_budget(+limit: Nat, +h: Nat, reached: {Nat.is_ge(h, limit) == True{} : Bool}) ->
    {Nat.sub(limit, h) == 0n : Nat}:
  match limit h:
    case 0n 0n: {==}
    case 0n 1n+p: {==}
    case 1n++l 0n: Empty.absurd({Nat.sub(1n+l, 0n) == 0n : Nat}, Move.absurd_bool(reached))
    case 1n++l 1n++p: no_budget(l, p, reached)

def past(+c: Cmp, limit: {Cmp.is_ge(c) == True{} : Bool}) -> {Cmp.is_lt(c) == False{} : Bool}:
  match c:
    case LT{}: Equal.sym(Bool, False{}, True{}, limit)
    case EQ{}: {==}
    case GT{}: {==}

def cutoff(+p: C.Position, +limit: {Nat.is_ge(C.clock(p), 100n) == True{} : Bool}) -> {Laws.value(p) == Laws.Draw{} : Laws.WDL}:
  PV.cutoff(p, past(Nat.cmp(C.clock(p), 100n), limit), Equal.trans(Laws.WDL, F.value(p), V.terminal(p), Laws.Draw{},
    F.at_cutoff(p, no_budget(100n, C.clock(p), limit)),
    cutoff_value(Nat.cmp(C.clock(p), 100n), Laws.in_check(p) && Laws.no_moves(Laws.moves(p)), limit)))

def Laws.fifty_move_draw(p, limit):
  cutoff(p, limit)

def mate_value(+below: Bool, +mate: Bool, under: {below == True{} : Bool}, checkmate: {mate == True{} : Bool}) ->
    {V.terminal_value(below, mate) == Laws.Loss{} : Laws.WDL}:
  %Equal.sym(Bool, below, True{}, under) : {V.terminal_value(_, mate) == Laws.Loss{} : Laws.WDL}
  %Equal.sym(Bool, mate, True{}, checkmate) : {V.terminal_value(True{}, _) == Laws.Loss{} : Laws.WDL}
  {==}

def checkmate(+p: C.Position, under: {Nat.is_lt(C.clock(p), 100n) == True{} : Bool},
              +mate: {Laws.in_check(p) && Laws.no_moves(Laws.moves(p)) == True{} : Bool}) -> {Laws.value(p) == Laws.Loss{} : Laws.WDL}:
  empty = K.and_right(Laws.in_check(p), Laws.no_moves(Laws.moves(p)), mate)
  Equal.trans(Laws.WDL, PV.value(p), V.terminal(p), Laws.Loss{}, PV.ended(p, empty),
    mate_value(Nat.is_lt(C.clock(p), 100n), Laws.in_check(p) && Laws.no_moves(Laws.moves(p)), under, mate))

def Laws.checkmate_loss(p, under, mate):
  checkmate(p, under, mate)

def no_mate(below: Bool) -> {V.terminal_value(below, False{}) == Laws.Draw{} : Laws.WDL}:
  match below:
    case True{}: {==}
    case False{}: {==}

def safe_value(+below: Bool, +check: Bool, +empty: Bool, safe: {check == False{} : Bool}) ->
    {V.terminal_value(below, check && empty) == Laws.Draw{} : Laws.WDL}:
  %Equal.sym(Bool, check, False{}, safe) : {V.terminal_value(below, _ && empty) == Laws.Draw{} : Laws.WDL}
  no_mate(below)

def unchecked(+check: Bool, +empty: Bool, stale: {Bool.not(check) && empty == True{} : Bool}) ->
    {check == False{} : Bool}:
  match check:
    case False{}: {==}
    case True{}: Equal.sym(Bool, False{}, True{}, stale)

def stalemate_value(+p: C.Position, +stale: {Bool.not(Laws.in_check(p)) && Laws.no_moves(Laws.moves(p)) == True{} : Bool}) -> {Laws.value(p) == Laws.Draw{} : Laws.WDL}:
  +empty = Laws.no_moves(Laws.moves(p))
  ended = PV.ended(p, K.and_right(Bool.not(Laws.in_check(p)), empty, stale))
  Equal.trans(Laws.WDL, PV.value(p), V.terminal(p), Laws.Draw{}, ended,
    safe_value(Nat.is_lt(C.clock(p), 100n), Laws.in_check(p), empty, unchecked(Laws.in_check(p), empty, stale)))

def Laws.stalemate_draw(p, stale):
  stalemate_value(p, stale)

def bare_weight(+board: C.Board, bare: B.Bare(board)) -> {W.board(board) == 0n : Nat}:
  match board:
    case Nil{}: {==}
    case C.Vacant{} <> +t:
      (_, rest) = bare
      bare_weight(t, rest)
    case C.Man{_, +k} <> +t:
      (one, rest) = bare
      %Equal.sym(Nat, W.kind(k), 0n, Equal.cong(C.KindOfMan, Nat, W.kind, k, C.King{}, B.king_id(k, one))) : {Nat.add(_, W.board(t)) == 0n : Nat}
      bare_weight(t, rest)

def bare_score(+p: C.Position, inv: Move.Invariant(p)) -> {F.value(p) == V.value(p) : Laws.WDL}:
  match p:
    case C.Pos{+b, +w, +r, +ep, +h}:
      (bare, _) = inv
      F.reduced(Nat.sub(100n, h), C.Pos{b, w, r, ep, h}, W.lower(0n, W.board(b), 1n, Equal.sym(Nat, W.board(b), 0n, bare_weight(b, bare)), Unit{}))

def invariant_value(+p: C.Position, +inv: Move.Invariant(p)) -> {F.value(p) == Laws.Draw{} : Laws.WDL}:
  %Equal.sym(Laws.WDL, F.value(p), V.value(p), bare_score(p, inv)) : {_ == Laws.Draw{} : Laws.WDL}
  inactive = V.no_extra(p, V.bare_inactive(p, inv))
  Equal.trans(Laws.WDL, V.value(p), V.terminal(p), Laws.Draw{}, V.inactive(Nat.sub(100n, C.clock(p)), p, inactive),
    safe_value(Nat.is_lt(C.clock(p), 100n), Laws.in_check(p), Laws.no_moves(Laws.moves(p)), no_check(p, inv)))

def drawn_children(+h: Nat, +xs: List<&2, C.MoveResult>, good: Move.GoodList(h, xs)) ->
    Drawn(~p => F.value(p), positions(xs)):
  match xs:
    case Nil{}: Unit{}
    case C.Played{_, +q, _} <> +tail:
      ((inv, clock), rest) = good
      (invariant_value(q, inv), drawn_children(h, tail, rest))

def best_draw(+xs: List<&2, C.MoveResult>, drawn: Drawn(~p => F.value(p), positions(xs)), live: {Laws.no_moves(xs) == False{} : Bool}) ->
    {Laws.best_child(~q => Laws.flip(F.value(q)), xs) == Laws.Draw{} : Laws.WDL}:
  match xs:
    case Nil{}: Empty.absurd({Laws.Loss{} == Laws.Draw{} : Laws.WDL}, Move.absurd_bool(Equal.sym(Bool, True{}, False{}, live)))
    case +head <> +tail:
      (one, rest) = drawn
      %Equal.sym(Laws.WDL, F.value(Laws.child(head)), Laws.Draw{}, one) :
        {List.foldl(~&2, ~C.MoveResult, ~Laws.WDL, ~v => m => Laws.better(v, Laws.flip(F.value(Laws.child(m)))), tail, Laws.better(Laws.Loss{}, Laws.flip(_))) == Laws.Draw{} : Laws.WDL}
      folded(~p => F.value(p), tail, Laws.Draw{}, {==}, rest)

def Laws.legal_moves_exact(p, m):
  Equal.trans(E.Rows, Laws.for_move(m, Laws.moves(p)), Laws.for_move(m, E.moves_to(p, 64n)), C.reference(p, m),
    Equal.cong(E.Rows, E.Rows, ms => Laws.for_move(m, ms), Laws.moves(p), E.moves_to(p, 64n), Fast.reference(p)), E.exact(p, m))

def optimal_kings(+p: C.Position, +inv: Move.Invariant(p), live: {Laws.no_moves(Laws.moves(p)) == False{} : Bool}) ->
    {F.value(p) == Laws.best_child(~q => Laws.flip(F.value(q)), Laws.moves(p)) : Laws.WDL}:
  good = good_suffix(~Laws.moves, ~q => m => Laws.legal_moves_exact(q, m), Laws.moves(p), [], p, inv, {==})
  %Equal.sym(Laws.WDL, F.value(p), Laws.Draw{}, invariant_value(p, inv)) :
    {_ == Laws.best_child(~q => Laws.flip(F.value(q)), Laws.moves(p)) : Laws.WDL}
  Equal.sym(Laws.WDL, Laws.best_child(~q => Laws.flip(F.value(q)), Laws.moves(p)), Laws.Draw{},
            best_draw(Laws.moves(p), drawn_children(C.clock(p), Laws.moves(p), good), live))

def exhausted_below(+limit: Nat, +h: Nat, zero: {Nat.sub(limit, h) == 0n : Nat}, below: {Nat.is_lt(h, limit) == True{} : Bool}) -> Empty:
  match limit h:
    case 0n 0n: Move.absurd_bool(below)
    case 0n 1n+_: Move.absurd_bool(below)
    case 1n++l 0n: succ_zero(l, zero)
    case 1n++l 1n++n: exhausted_below(l, n, zero, below)

def three_man_layer(+f: Nat, +p: C.Position, +eq: {Nat.sub(100n, C.clock(p)) == f : Nat}, +one: {W.pieces(p) == 1n : Nat}, +room: W.Le(W.pieces(p), 1n),
                below: {Nat.is_lt(C.clock(p), 100n) == True{} : Bool}, +live: {Laws.no_moves(Laws.moves(p)) == False{} : Bool}) ->
    {V.value(p) == Laws.best_child(~q => Laws.flip(V.value(q)), Laws.moves(p)) : Laws.WDL}:
  match f:
    case 0n: Empty.absurd({V.value(p) == Laws.best_child(~q => Laws.flip(V.value(q)), Laws.moves(p)) : Laws.WDL}, exhausted_below(100n, C.clock(p), eq, below))
    case 1n++n:
      +h = C.clock(p)
      +m = W.pieces(p)
      present = Equal.trans(Bool, QM.active(p), Nat.is_eq(m, 1n), True{}, V.activity(p, room), Equal.cong(Nat, Bool, v => Nat.is_eq(v, 1n), m, 1n, one))
      next = Pair.snd({Nat.is_lt(h, 100n) == True{} : Bool}, {Nat.sub(100n, 1n+h) == n : Nat}, budget_step(100n, h, n, eq))
      %Equal.sym(Nat, Nat.sub(100n, h), 1n+n, eq) :
        {V.at_depth(_, p) == Laws.best_child(~q => Laws.flip(V.value(q)), Laws.moves(p)) : Laws.WDL}
      Equal.trans(Laws.WDL, V.at_depth(1n+n, p), V.fold(n, Laws.moves(p), Laws.Loss{}),
        Laws.best_child(~q => Laws.flip(V.value(q)), Laws.moves(p)),
        V.at_live(p, n, V.has_moves(QM.active(p), Laws.no_moves(Laws.moves(p)), present, live)),
        V.best(n, h, m, Laws.moves(p), Laws.Loss{}, room, P.legal(p, W.weaken(m, 1n, room)), next))

def material_weight(+c: M.Class, +p: C.Position, playable: A.Playable(c, p)) -> {W.pieces(p) == W.total(c) : Nat}:
  match p:
    case C.Pos{+b, _, _, _, _}:
      (cls, _) = playable
      W.classified(b, c, cls)

def three_weight(+x: A.Piece, +p: C.Position, playable: A.Playable(A.single_material(x), p)) -> {W.pieces(p) == 1n : Nat}:
  Equal.trans(Nat, W.pieces(p), W.total(A.single_material(x)), 1n, material_weight(A.single_material(x), p, playable), A.three_weight(x))

def one_bound(+n: Nat, eq: {n == 1n : Nat}) -> W.Le(n, 1n):
  W.lower(1n, n, 1n, Equal.sym(Nat, n, 1n, eq), Unit{})

def small_optimal(+p: C.Position, +room: W.Le(W.pieces(p), 1n),
    old: {V.value(p) == Laws.best_child(~q => Laws.flip(V.value(q)), Laws.moves(p)) : Laws.WDL}) ->
    {F.value(p) == Laws.best_child(~q => Laws.flip(F.value(q)), Laws.moves(p)) : Laws.WDL}:
  +n = W.pieces(p)
  +h = C.clock(p)
  %Equal.sym(Laws.WDL, F.value(p), V.value(p), F.reduced(Nat.sub(100n, h), p, room)) :
    {_ == Laws.best_child(~q => Laws.flip(F.value(q)), Laws.moves(p)) : Laws.WDL}
  Equal.trans(Laws.WDL, V.value(p), Laws.best_child(~q => Laws.flip(V.value(q)), Laws.moves(p)),
    Laws.best_child(~q => Laws.flip(F.value(q)), Laws.moves(p)), old,
    F.reduced_best(h, n, Laws.moves(p), Laws.Loss{}, room, P.legal(p, W.weaken(n, 1n, room))))

def three_optimal(+p: C.Position, +one: {W.pieces(p) == 1n : Nat}, below: {Nat.is_lt(C.clock(p), 100n) == True{} : Bool},
                  live: {Laws.no_moves(Laws.moves(p)) == False{} : Bool}) ->
    {F.value(p) == Laws.best_child(~q => Laws.flip(F.value(q)), Laws.moves(p)) : Laws.WDL}:
  +room = one_bound(W.pieces(p), one)
  small_optimal(p, room, three_man_layer(Nat.sub(100n, C.clock(p)), p, {==}, one, room, below, live))

def four_optimal(+f: Nat, +p: C.Position, +eq: {Nat.sub(100n, C.clock(p)) == f : Nat}, +two: {W.pieces(p) == 2n : Nat},
                 below: {Nat.is_lt(C.clock(p), 100n) == True{} : Bool}, live: {Laws.no_moves(Laws.moves(p)) == False{} : Bool}) ->
    {F.value(p) == Laws.best_child(~q => Laws.flip(F.value(q)), Laws.moves(p)) : Laws.WDL}:
  match f:
    case 0n: Empty.absurd({F.value(p) == Laws.best_child(~q => Laws.flip(F.value(q)), Laws.moves(p)) : Laws.WDL}, exhausted_below(100n, C.clock(p), eq, below))
    case 1n++n:
      +h = C.clock(p)
      +m = W.pieces(p)
      +room = W.lower(2n, m, 2n, Equal.sym(Nat, m, 2n, two), Unit{})
      next = Pair.snd({Nat.is_lt(h, 100n) == True{} : Bool}, {Nat.sub(100n, 1n+h) == n : Nat}, budget_step(100n, h, n, eq))
      %Equal.sym(Nat, Nat.sub(100n, h), 1n+n, eq) : {F.layer(_, p) == Laws.best_child(~q => Laws.flip(F.value(q)), Laws.moves(p)) : Laws.WDL}
      Equal.trans(Laws.WDL, F.layer(1n+n, p), F.fold(n, Laws.moves(p), Laws.Loss{}), Laws.best_child(~q => Laws.flip(F.value(q)), Laws.moves(p)),
        F.at_live(n, p, Equal.cong(Nat, Bool, W.single, m, 2n, two), live),
        F.best(n, h, m, Laws.moves(p), Laws.Loss{}, room, P.legal(p, room), next))

def bare_room(+p: C.Position, inv: Move.Invariant(p)) -> W.Le(W.pieces(p), 2n):
  match p:
    case C.Pos{+b, _, _, _, _}:
      (bare, _) = inv
      W.lower(0n, W.board(b), 2n, Equal.sym(Nat, W.board(b), 0n, bare_weight(b, bare)), Unit{})

def two_bound(+n: Nat, eq: {n == 2n : Nat}) -> W.Le(n, 2n):
  W.lower(2n, n, 2n, Equal.sym(Nat, n, 2n, eq), Unit{})

def pawn_weight(+pair: A.PawnEnding) -> {PV.legacy(W.total(A.pawn_material(pair))) == False{} : Bool}:
  match pair:
    case A.LonePawn{}: {==}
    case A.Allied{A.Officer{A.Queen{}}}: {==}
    case A.Allied{A.Officer{A.Rook{}}}: {==}
    case A.Allied{A.Officer{A.Bishop{}}}: {==}
    case A.Allied{A.Officer{A.Knight{}}}: {==}
    case A.Allied{A.Pawn{}}: {==}
    case A.Opposed{A.Officer{A.Queen{}}}: {==}
    case A.Opposed{A.Officer{A.Rook{}}}: {==}
    case A.Opposed{A.Officer{A.Bishop{}}}: {==}
    case A.Opposed{A.Officer{A.Knight{}}}: {==}
    case A.Opposed{A.Pawn{}}: {==}

def optimal(+family: A.Family, +p: C.Position, domain: A.Playable(A.domain(family), p),
            below: {Nat.is_lt(C.clock(p), 100n) == True{} : Bool}, live: {Laws.no_moves(Laws.moves(p)) == False{} : Bool}) ->
    {Laws.value(p) == Laws.best_child(~q => Laws.flip(Laws.value(q)), Laws.moves(p)) : Laws.WDL}:
  match family:
    case A.Kings{}:
      +inv = playable_invariant(p, domain)
      PV.old_optimal(p, bare_room(p, inv), optimal_kings(p, inv, live))
    case A.Three{+x}:
      +one = three_weight(x, p, domain)
      PV.old_optimal(p, W.weaken(W.pieces(p), 1n, one_bound(W.pieces(p), one)), three_optimal(p, one, below, live))
    case A.Four{+pair}:
      +two = Equal.trans(Nat, W.pieces(p), W.total(A.material(pair)), 2n, material_weight(A.material(pair), p, domain), A.two(pair))
      PV.old_optimal(p, two_bound(W.pieces(p), two), four_optimal(Nat.sub(100n, C.clock(p)), p, {==}, two, below, live))
    case A.Pawns{+pair}:
      big = Equal.trans(Bool, PV.legacy(W.pieces(p)), PV.legacy(W.total(A.pawn_material(pair))), False{},
        Equal.cong(Nat, Bool, PV.legacy, W.pieces(p), W.total(A.pawn_material(pair)), material_weight(A.pawn_material(pair), p, domain)), pawn_weight(pair))
      PV.optimal(p, big, below, live)

def playable_family(+m: M.Class, +p: C.Position, size: {Family.small_size(M.piece_count(m)) == True{} : Bool},
    playable: A.Playable(M.canonical(m), p)) -> A.Playable(A.domain(Family.family(m)), p):
  %Family.classified(m, size) : A.Playable(_, p)
  playable

def board_playable(+p: C.Position, admitted: {Laws.admissible(p) == True{} : Bool}) ->
    A.Playable(M.canonical(M.of_position(p)), p):
  match p:
    case C.Pos{board, w, _, _, _}: ({==}, admitted)

# Three or more non-kings always use the general WDL recurrence.
def large_count(+n: Nat, large: {Family.small_size(2n+n) == False{} : Bool}) -> {PV.legacy(n) == False{} : Bool}:
  match n:
    case 0n: large
    case 1n+0n: large
    case 2n+0n: large
    case 3n+_: {==}

def large_weight(+c: M.Class, large: {Family.small_size(M.piece_count(c)) == False{} : Bool}) -> {PV.legacy(W.total(c)) == False{} : Bool}:
  match c:
    case M.Versus{Material.Army{0n, +n, +b, +r, +q}, Material.Army{0n, +y, +x, +v, +u}}:
      large_count(W.total(M.Versus{Material.Army{0n, n, b, r, q}, Material.Army{0n, y, x, v, u}}), large)
    case M.Versus{Material.Army{0n, +n, +b, +r, +q}, Material.Army{1n++p, +y, +x, +v, +u}}:
      +first = W.side(Material.Army{0n, n, b, r, q})
      +second = {Material.Army{p, y, x, v, u} : Material.Army}
      %Equal.sym(Nat, W.side(Material.add(C.Pawn{}, second)), 3n+W.side(second), W.raised(C.Pawn{}, second)) :
        {PV.legacy(Nat.add(first, _)) == False{} : Bool}
      %Equal.sym(Nat, Nat.add(first, 3n+W.side(second)), 3n+Nat.add(first, W.side(second)), W.swap(first, 3n, W.side(second))) :
        {PV.legacy(_) == False{} : Bool}
      {==}
    case M.Versus{Material.Army{1n++p, +n, +b, +r, +q}, +other}:
      +first = {Material.Army{p, n, b, r, q} : Material.Army}
      %Equal.sym(Nat, W.side(Material.add(C.Pawn{}, first)), 3n+W.side(first), W.raised(C.Pawn{}, first)) :
        {PV.legacy(Nat.add(_, W.side(other))) == False{} : Bool}
      {==}

def large_position(+p: C.Position, large: {Family.small_size(M.piece_count(M.of_position(p))) == False{} : Bool}) -> {PV.legacy(W.pieces(p)) == False{} : Bool}:
  match p:
    case C.Pos{+b, _, _, _, _}:
      +c = M.armies(b)
      Equal.trans(Bool, PV.legacy(W.board(b)), PV.legacy(W.total(c)), False{},
        Equal.cong(Nat, Bool, PV.legacy, W.board(b), W.total(c), W.counts(b)), large_weight(c, large))

def optimal_supported(+p: C.Position, +small: Bool, size: {Family.small_size(M.piece_count(M.of_position(p))) == small : Bool},
    admitted: {Laws.admissible(p) == True{} : Bool},
    below: {Nat.is_lt(C.clock(p), 100n) == True{} : Bool}, live: {Laws.no_moves(Laws.moves(p)) == False{} : Bool}) ->
    {Laws.value(p) == Laws.best_child(~q => Laws.flip(Laws.value(q)), Laws.moves(p)) : Laws.WDL}:
  match small:
    case True{}:
      +m = M.of_position(p)
      optimal(Family.family(m), p, playable_family(m, p, size, board_playable(p, admitted)), below, live)
    case False{}: PV.optimal(p, large_position(p, size), below, live)

def Laws.optimal_play(p, domain, below, live):
  (_, admitted) = domain
  optimal_supported(p, Family.small_size(M.piece_count(M.of_position(p))), {==}, admitted, below, live)

def three_correct(make: @+prefix:U32 -> Layers.Table, +x: A.Piece, +p: C.Position, root: A.Playable(A.single_material(x), p),
    generated: @+piece:A.Piece -> @+q:C.Position -> A.Playable(A.single_material(piece), q) ->
      {QT.probe(piece, make(I.prefix(piece)), q) == Some{V.value(q)} : Maybe<Laws.WDL>}) ->
    {QT.probe(x, make(I.prefix(x)), p) == Some{Laws.value(p)} : Maybe<Laws.WDL>}:
  match p:
    case C.Pos{+b, +w, +r, +ep, +h}:
      (mat, adm) = root
      +cls = {mat : {M.class_of(b) == A.single_material(x) : M.Class}}
      +admitted = {adm : {Material.admissible(b, w) == True{} : Bool}}
      +pos = {C.Pos{b, w, r, ep, h} : C.Position}
      +room = one_bound(W.pieces(pos), three_weight(x, pos, (cls, admitted)))
      same = Equal.trans(Laws.WDL, PV.value(pos), F.value(pos), V.value(pos), PV.old_score(pos, PV.old(W.pieces(pos), W.weaken(W.pieces(pos), 1n, room))), F.reduced(Nat.sub(100n, h), pos, room))
      %Equal.sym(Laws.WDL, Laws.value(pos), V.value(pos), same) : {QT.probe(x, make(I.prefix(x)), pos) == Some{_} : Maybe<Laws.WDL>}
      generated(x, pos, (cls, admitted))

def kings_correct(+p: C.Position, root: A.Playable(B.material(), p)) ->
    {probe_material(Kings{Table.generate()}, p) == Some{Laws.value(p)} : Maybe<Laws.WDL>}:
  match p:
    case C.Pos{+b, +w, +r, +ep, +h}:
      (mat, adm) = root
      +cls = {mat : {M.class_of(b) == B.material() : M.Class}}
      +admitted = {adm : {Material.admissible(b, w) == True{} : Bool}}
      +pos = {C.Pos{b, w, r, ep, h} : C.Position}
      +inv = playable_invariant(pos, (cls, admitted))
      probe_value(~Laws.value, pos, probe_member(pos, (cls, admitted)), Equal.trans(Laws.WDL, PV.value(pos), F.value(pos), Laws.Draw{},
        PV.old_score(pos, PV.old(W.pieces(pos), bare_room(pos, inv))), invariant_value(pos, inv)))

def four_table_correct(+width: Nat, +tables: FT.Tables, +pair: A.Pairing, +p: C.Position, root: A.Playable(A.material(pair), p),
    checked: @+q:C.Position -> A.Playable(A.material(pair), q) -> {FT.probe(width, pair, tables, q) == Some{F.value(q)} : Maybe<Laws.WDL>}) ->
    {FT.probe(width, pair, tables, p) == Some{PV.value(p)} : Maybe<Laws.WDL>}:
  match p:
    case C.Pos{+b, +w, +r, +ep, +h}:
      (mat, ok) = root
      +cls = {mat : {M.class_of(b) == A.material(pair) : M.Class}}
      +pos = {C.Pos{b, w, r, ep, h} : C.Position}
      two = Equal.trans(Nat, W.board(b), W.total(A.material(pair)), 2n, W.classified(b, A.material(pair), cls), A.two(pair))
      %Equal.sym(Laws.WDL, PV.value(pos), F.value(pos), PV.old_score(pos, PV.old(W.pieces(pos), two_bound(W.pieces(pos), two)))) :
        {FT.probe(width, pair, tables, pos) == Some{_} : Maybe<Laws.WDL>}
      checked(pos, (cls, ok))

def four_correct(+width: Nat, four: @+pair:A.Pairing -> FT.Tables, +pair: A.Pairing, +p: C.Position, root: A.Playable(A.material(pair), p),
    generated: @+a:A.Pairing -> @+q:C.Position -> A.Playable(A.material(a), q) -> {FT.probe(width, a, four(a), q) == Some{F.value(q)} : Maybe<Laws.WDL>}) ->
    {FT.probe(width, pair, four(pair), p) == Some{PV.value(p)} : Maybe<Laws.WDL>}:
  four_table_correct(width, four(pair), pair, p, root, +q => admitted => generated(pair, q, admitted))

def table_correct(+width: Nat, make: @+prefix:U32 -> Layers.Table, four: @+pair:A.Pairing -> FT.Tables, pawn: @+pair:A.PawnEnding -> PC.Book, +family: A.Family, +p: C.Position, root: A.Playable(A.domain(family), p),
    three_ok: @+piece:A.Piece -> @+q:C.Position -> A.Playable(A.single_material(piece), q) ->
      {QT.probe(piece, make(I.prefix(piece)), q) == Some{V.value(q)} : Maybe<Laws.WDL>},
    four_ok: @+pair:A.Pairing -> @+q:C.Position -> A.Playable(A.material(pair), q) ->
      {FT.probe(width, pair, four(pair), q) == Some{F.value(q)} : Maybe<Laws.WDL>},
    pawn_ok: @+pair:A.PawnEnding -> @+q:C.Position -> A.Playable(A.pawn_material(pair), q) ->
      {PT.probe(pair, pawn(pair), q) == Some{PV.value(q)} : Maybe<Laws.WDL>}) ->
    {probe_material(build(width, make, four, pawn, family), p) == Some{Laws.value(p)} : Maybe<Laws.WDL>}:
  match family:
    case A.Kings{}: kings_correct(p, root)
    case A.Three{+x}: three_correct(make, x, p, root, three_ok)
    case A.Four{+pair}: four_correct(width, four, pair, p, root, four_ok)
    case A.Pawns{+pair}: pawn_ok(pair, p, root)

def generated_correct(+castling: Bool, +family: A.Family, +p: C.Position, root: A.Playable(A.domain(family), p)) ->
    {probe_material(generate(castling, family), p) == Some{Laws.value(p)} : Maybe<Laws.WDL>}:
  +three = Castle.width(castling, 20n)
  +four = {25n : Nat}
  +pawn = Castle.width(castling, 19n)
  +lower = capture_width(family, three)
  table_correct(four, One.generate(three), FT.generate(four, lower), PT.generate(castling, pawn, four, lower),
    family, p, root, QT.correct(three), FT.correct(four, lower), PT.correct(castling, pawn, four, lower))

def checked_material(+castling: Bool, +material: M.Class, +p: C.Position, +supported: {Family.small_size(M.piece_count(material)) == True{} : Bool},
    playable: A.Playable(M.canonical(material), p)) ->
    {probe_material(generate_class(castling, material, Family.small_size(M.piece_count(material))), p) == Some{Laws.value(p)} : Maybe<Laws.WDL>}:
  %Equal.sym(Bool, Family.small_size(M.piece_count(material)), True{}, supported) :
    {probe_material(generate_class(castling, material, _), p) == Some{Laws.value(p)} : Maybe<Laws.WDL>}
  generated_correct(castling, Family.family(material), p, playable_family(material, p, supported, playable))

def grouped_correct(make: @+c:M.Class -> PC.Book, +m: M.Class, +p: C.Position, playable: A.Playable(M.canonical(m), p),
    verified: @+c:M.Class -> @+q:C.Position -> A.Playable(c, q) ->
      {Grouped.probe(c, make(c), q) == Some{PV.value(q)} : Maybe<Laws.WDL>}) ->
    {probe_material(generate_grouped(make, m, True{}), p) == Some{Laws.value(p)} : Maybe<Laws.WDL>}:
  verified(M.canonical(m), p, playable)

def supported_table(+castling: Bool, +m: M.Class, +p: C.Position, +small: Bool, size: {Family.small_size(M.piece_count(m)) == small : Bool},
    covered: {M.supported(m) == True{} : Bool}, playable: A.Playable(M.canonical(m), p)) ->
    {probe_material(generate_class(castling, m, Family.small_size(M.piece_count(m))), p) == Some{Laws.value(p)} : Maybe<Laws.WDL>}:
  match small:
    case True{}: checked_material(castling, m, p, size, playable)
    case False{}:
      %Equal.sym(Bool, Family.small_size(M.piece_count(m)), False{}, size) :
        {probe_material(generate_class(castling, m, _), p) == Some{Laws.value(p)} : Maybe<Laws.WDL>}
      %Equal.sym(Bool, M.supported(m), True{}, covered) :
        {probe_material(generate_grouped(Grouped.full(castling), m, _), p) == Some{Laws.value(p)} : Maybe<Laws.WDL>}
      grouped_correct(Grouped.full(castling), m, p, playable, Grouped.full_correct(castling))

def probe_selected(+castling: Bool, +table: Tablebase, +p: C.Position,
    correct: {probe_material(table, p) == Some{Laws.value(p)} : Maybe<Laws.WDL>}) ->
    {probe_castling(castling, castling, table, p) == Some{Laws.value(p)} : Maybe<Laws.WDL>}:
  match castling:
    case True{}: correct
    case False{}: correct

def Laws.tablebase_correct(p, domain, zero, valid):
  (covered, admitted) = domain
  +castling = Laws.has_castling_rights(p)
  +m = M.of_position(p)
  +small = Family.small_size(M.piece_count(m))
  probe_selected(castling, generate_class(castling, m, small), p,
    supported_table(castling, m, p, small, {==}, covered, board_playable(p, admitted)))

def reject_castling(+rights: Bool, +table: Tablebase, +p: C.Position) ->
    {probe_castling(Bool.not(rights), rights, table, p) == None{} : Maybe<Laws.WDL>}:
  match rights:
    case True{}: {==}
    case False{}: {==}

def Laws.wrong_castling(p, white, black):
  +rights = Laws.has_castling_rights(p)
  +m = {M.Versus{white, black} : M.Class}
  reject_castling(rights, generate_class(Bool.not(rights), m, Family.small_size(M.piece_count(m))), p)
