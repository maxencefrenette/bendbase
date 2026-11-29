# Link the material-specific generators and prove the common WDL laws.
import Base
import ../laws/move_rules.bend as C
import ../laws/laws.bend as Laws
import ../laws/material.bend as M
import ./kvk_table.bend as Table
import ./bare_board.bend as B
import ./kvk_move.bend as Move
import ./move_exact.bend as E
import ./king_safety.bend as K
import ./three_man_material.bend as X
import ./three_man_move.bend as QM
import ./three_man_value.bend as V
import ./three_man_table.bend as QT
import ./three_man_layers.bend as Layers
import ./three_man_index.bend as I
import ./three_man_moves_fast.bend as Fast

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

def exhausted(+limit: Nat, +h: Nat, eq: {Nat.sub(limit, h) == 0n : Nat}) -> {Nat.is_ge(h, limit) == True{} : Bool}:
  match limit h:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n++l 0n: Empty.absurd({Nat.is_ge(0n, 1n+l) == True{} : Bool}, succ_zero(l, eq))
    case 1n++l 1n++p: exhausted(l, p, eq)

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

def Ready(+f: Nat, ps: List<&2, C.Position>) -> Data:
  match ps:
    case Nil{}: Unit
    case +p <> tail:
      Sigma<&2, &2, Move.Invariant(p), _ => Sigma<&2, &2, {Nat.sub(100n, C.clock(p)) == f : Nat}, _ => Ready(f, tail)>>

def budget_at(+p: C.Position, +h: Nat, +f: Nat, clock: {C.clock(p) == 1n+h : Nat},
              next: {Nat.sub(100n, 1n+h) == f : Nat}) -> {Nat.sub(100n, C.clock(p)) == f : Nat}:
  %Equal.sym(Nat, C.clock(p), 1n+h, clock) : {Nat.sub(100n, _) == f : Nat}
  next

def children_ready(+f: Nat, +h: Nat, +xs: List<&2, C.MoveResult>, +next: {Nat.sub(100n, 1n+h) == f : Nat},
                   good: Move.GoodList(h, xs)) -> Ready(f, positions(xs)):
  match xs:
    case Nil{}: Unit{}
    case C.Played{_, +p, _} <> +tail:
      ((inv, clock), rest) = good
      (inv, budget_at(p, h, f, clock, next), children_ready(f, h, tail, next, rest))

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

def select_layer(~score: C.Position -> Laws.WDL, +xs: List<&2, C.MoveResult>, drawn: Drawn(~score, positions(xs)),
                 +p: C.Position, empty_case: {Laws.no_moves(xs) == True{} : Bool} -> {score(p) == Laws.Draw{} : Laws.WDL},
                 live_case: {Laws.no_moves(xs) == False{} : Bool} -> {score(p) == Laws.best_child(~q => Laws.flip(score(q)), xs) : Laws.WDL}) ->
    {score(p) == Laws.Draw{} : Laws.WDL}:
  match xs:
    case Nil{}: empty_case({==})
    case +head <> +tail:
      (one, rest) = drawn
      %Equal.sym(Laws.WDL, score(p), Laws.best_child(~q => Laws.flip(score(q)), head <> tail), live_case({==})) : {_ == Laws.Draw{} : Laws.WDL}
      %Equal.sym(Laws.WDL, score(Laws.child(head)), Laws.Draw{}, one) :
        {List.foldl(~&2, ~C.MoveResult, ~Laws.WDL, ~v => m => Laws.better(v, Laws.flip(score(Laws.child(m)))), tail, Laws.better(Laws.Loss{}, Laws.flip(_))) == Laws.Draw{} : Laws.WDL}
      folded(~score, tail, Laws.Draw{}, {==}, rest)

def stalemate_premise(+p: C.Position, +xs: List<&2, C.MoveResult>, safe: {Laws.in_check(p) == False{} : Bool},
                      empty: {Laws.no_moves(xs) == True{} : Bool}) -> {Bool.not(Laws.in_check(p)) && Laws.no_moves(xs) == True{} : Bool}:
  %Equal.sym(Bool, Laws.in_check(p), False{}, safe) : {Bool.not(_) && Laws.no_moves(xs) == True{} : Bool}
  empty

def below_limit(+limit: Nat, +h: Nat, +f: Nat, eq: {Nat.sub(limit, h) == 1n+f : Nat}) -> {Nat.is_lt(h, limit) == True{} : Bool}:
  Pair.fst({Nat.is_lt(h, limit) == True{} : Bool}, {Nat.sub(limit, 1n+h) == f : Nat}, budget_step(limit, h, f, eq))

# Induct on the remaining quiet plies, max(100 - clock, 0), for arbitrary
# king placements. At zero the cutoff draws. A legal KvK move adds one
# to the clock, so every child in the inductive step has one fewer ply.
def batch(
  ~moves: C.Position -> List<&2, C.MoveResult>, ~score: C.Position -> Laws.WDL,
  ~exact: @p:C.Position -> @m:C.Move -> {Laws.for_move(m, moves(p)) == C.reference(p, m) : List<&2, C.MoveResult>},
  ~cutoff: @p:C.Position -> {Nat.is_ge(C.clock(p), 100n) == True{} : Bool} -> {score(p) == Laws.Draw{} : Laws.WDL},
  ~stalemate: @p:C.Position -> {Bool.not(Laws.in_check(p)) && Laws.no_moves(moves(p)) == True{} : Bool} -> {score(p) == Laws.Draw{} : Laws.WDL},
  ~optimal: @p:C.Position -> Move.Invariant(p) -> {Nat.is_lt(C.clock(p), 100n) == True{} : Bool} -> {Laws.no_moves(moves(p)) == False{} : Bool} ->
    {score(p) == Laws.best_child(~q => Laws.flip(score(q)), moves(p)) : Laws.WDL},
  +fuel: Nat, +ps: List<&2, C.Position>, ready: Ready(fuel, ps)) -> Drawn(~score, ps):
  match fuel ps:
    case _ Nil{}: Unit{}
    case 0n +p <> +tail:
      (inv, eq, rest) = ready
      (cutoff(p, exhausted(100n, C.clock(p), eq)), batch(~moves, ~score, ~exact, ~cutoff, ~stalemate, ~optimal, 0n, tail, rest))
    case 1n++f +p <> +tail:
      (+inv, +eq, rest) = ready
      +children = moves(p)
      +h = C.clock(p)
      good = good_suffix(~moves, ~exact, children, [], p, inv, {==})
      budgets = budget_step(100n, h, f, eq)
      child_budget = Pair.snd({Nat.is_lt(h, 100n) == True{} : Bool}, {Nat.sub(100n, 1n+h) == f : Nat}, budgets)
      below = below_limit(100n, h, f, eq)
      children_proved = batch(~moves, ~score, ~exact, ~cutoff, ~stalemate, ~optimal,
                              f, positions(children), children_ready(f, h, children, child_budget, good))
      one = select_layer(~score, children, children_proved, p,
        empty => stalemate(p, stalemate_premise(p, children, no_check(p, inv), empty)),
        has_move => optimal(p, inv, below, has_move))
      (one, batch(~moves, ~score, ~exact, ~cutoff, ~stalemate, ~optimal, 1n+f, tail, rest))

def playable_invariant(+p: C.Position, playable: Laws.Playable(B.material(), p)) -> Move.Invariant(p):
  match p:
    case C.Pos{+board, +w, _, _, _}:
      (material, admissible) = playable
      (B.from_class(board, material), K.and_right(
        Nat.is_eq(List.length(&2, C.Cell, board), 64n) &&
        Nat.is_eq(M.king_count(True{}, board), 1n) && Nat.is_eq(M.king_count(False{}, board), 1n) &&
        M.pawn_ranks(board, 0),
        C.king_safe(64n, board, Bool.not(w)), admissible))

def first(~score: C.Position -> Laws.WDL, +p: C.Position, one: Drawn(~score, [p])) -> {score(p) == Laws.Draw{} : Laws.WDL}:
  (result, rest) = one
  result

def bare_kings_draw(
  ~moves: C.Position -> List<&2, C.MoveResult>, ~score: C.Position -> Laws.WDL,
  ~exact: @p:C.Position -> @m:C.Move -> {Laws.for_move(m, moves(p)) == C.reference(p, m) : List<&2, C.MoveResult>},
  ~cutoff: @p:C.Position -> {Nat.is_ge(C.clock(p), 100n) == True{} : Bool} -> {score(p) == Laws.Draw{} : Laws.WDL},
  ~stalemate: @p:C.Position -> {Bool.not(Laws.in_check(p)) && Laws.no_moves(moves(p)) == True{} : Bool} -> {score(p) == Laws.Draw{} : Laws.WDL},
  ~optimal: @p:C.Position -> Move.Invariant(p) -> {Nat.is_lt(C.clock(p), 100n) == True{} : Bool} -> {Laws.no_moves(moves(p)) == False{} : Bool} ->
    {score(p) == Laws.best_child(~q => Laws.flip(score(q)), moves(p)) : Laws.WDL},
  +p: C.Position, playable: Laws.Playable(B.material(), p)) -> {score(p) == Laws.Draw{} : Laws.WDL}:
  first(~score, p, batch(~moves, ~score, ~exact, ~cutoff, ~stalemate, ~optimal,
                       Nat.sub(100n, C.clock(p)), [p], (playable_invariant(p, playable), {==}, Unit{})))

type Tablebase is Data:
  Kings{table: Table.Table}
  ThreeMan{piece: X.Extra, table: Layers.Table}

def Laws.Table():
  Tablebase

def build(make: @+prefix:U32 -> Layers.Table, material: M.Supported) -> Tablebase:
  match material:
    case M.KvK{}: Kings{Table.generate()}
    case M.KQvK{}: ThreeMan{X.Queen{}, make(I.prefix(X.Queen{}))}
    case M.KBvK{}: ThreeMan{X.Bishop{}, make(I.prefix(X.Bishop{}))}
    case M.KNvK{}: ThreeMan{X.Knight{}, make(I.prefix(X.Knight{}))}

def Laws.generate(material):
  build(Layers.generate(20n, 100n, 0n), material)

def as_wdl(a: Table.Answer) -> Maybe<Laws.WDL>:
  match a:
    case Table.Draw{}: Some{Laws.Draw{}}
    case Table.Outside{}: None{}

def Laws.probe(t, p):
  match t:
    case Kings{table}: as_wdl(Table.probe(table, p))
    case ThreeMan{piece, table}: QT.probe(piece, table, p)

def covered(+c: M.Class, eq: {c == B.material() : M.Class}) -> {Table.covers(c) == True{} : Bool}:
  %Equal.sym(M.Class, c, B.material(), eq) : {Table.covers(_) == True{} : Bool}
  {==}

def hit(+ok: Bool, yes: {ok == True{} : Bool}) -> {as_wdl(Table.answer(ok)) == Some{Laws.Draw{}} : Maybe<Laws.WDL>}:
  %Equal.sym(Bool, ok, True{}, yes) : {as_wdl(Table.answer(_)) == Some{Laws.Draw{}} : Maybe<Laws.WDL>}
  {==}

# Membership and game value are independent: probe membership once, then
# apply the quiet-ply induction to the same abstract position.
def member_on(valid: @+board:C.Board -> Bool -> Bool, +board: C.Board, +w: Bool, +rights: U32, +ep: U32, +clock: Nat,
              material: {M.class_of(board) == B.material() : M.Class}, admitted: {valid(board, w) == True{} : Bool}) ->
    {Table.belongs(valid, C.Pos{board, w, rights, ep, clock}) == True{} : Bool}:
  B.both_true(Table.covers(M.class_of(board)), valid(board, w), covered(M.class_of(board), material), admitted)

def member_at(+p: C.Position, root: Laws.Root(B.material(), p)) -> {Table.belongs(M.admissible, p) == True{} : Bool}:
  match p:
    case C.Pos{+board, +white, +rights, +ep, +clock}:
      (playable, _) = root
      (material, admissible) = playable
      member_on(M.admissible, board, white, rights, ep, clock, material, admissible)

def probe_member(+p: C.Position, root: Laws.Root(B.material(), p)) ->
    {Laws.probe(Laws.generate(M.KvK{}), p) == Some{Laws.Draw{}} : Maybe<Laws.WDL>}:
  hit(Table.belongs(M.admissible, p), member_at(p, root))

def probe_value(~score: C.Position -> Laws.WDL, +p: C.Position,
               hit: {Laws.probe(Laws.generate(M.KvK{}), p) == Some{Laws.Draw{}} : Maybe<Laws.WDL>},
               draw: {score(p) == Laws.Draw{} : Laws.WDL}) ->
    {Laws.probe(Laws.generate(M.KvK{}), p) == Some{score(p)} : Maybe<Laws.WDL>}:
  %Equal.sym(Laws.WDL, score(p), Laws.Draw{}, draw) : {Laws.probe(Laws.generate(M.KvK{}), p) == Some{_} : Maybe<Laws.WDL>}
  hit

def kvk_probe_correct(
  ~moves: C.Position -> List<&2, C.MoveResult>, ~score: C.Position -> Laws.WDL,
  ~exact: @p:C.Position -> @m:C.Move -> {Laws.for_move(m, moves(p)) == C.reference(p, m) : List<&2, C.MoveResult>},
  ~cutoff: @p:C.Position -> {Nat.is_ge(C.clock(p), 100n) == True{} : Bool} -> {score(p) == Laws.Draw{} : Laws.WDL},
  ~stalemate: @p:C.Position -> {Bool.not(Laws.in_check(p)) && Laws.no_moves(moves(p)) == True{} : Bool} -> {score(p) == Laws.Draw{} : Laws.WDL},
  ~optimal: @p:C.Position -> Move.Invariant(p) -> {Nat.is_lt(C.clock(p), 100n) == True{} : Bool} -> {Laws.no_moves(moves(p)) == False{} : Bool} ->
    {score(p) == Laws.best_child(~q => Laws.flip(score(q)), moves(p)) : Laws.WDL},
  +p: C.Position, root: Laws.Root(B.material(), p)) -> {Laws.probe(Laws.generate(M.KvK{}), p) == Some{score(p)} : Maybe<Laws.WDL>}:
  match p:
    case C.Pos{+board, +white, +rights, +ep, +h}:
      (playable, _) = root
      (m, a) = playable
      +material = {m : {M.class_of(board) == B.material() : M.Class}}
      +admissible = {a : {M.admissible(board, white) == True{} : Bool}}
      +pos = {C.Pos{board, white, rights, ep, h} : C.Position}
      probe_value(~score, pos, probe_member(pos, ((material, admissible), {==})),
                  bare_kings_draw(~moves, ~score, ~exact, ~cutoff, ~stalemate, ~optimal, pos, (material, admissible)))

def Laws.moves(p):
  V.moves(p)

def Laws.value(p):
  V.value(p)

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

def cutoff(+p: C.Position, +limit: {Nat.is_ge(C.clock(p), 100n) == True{} : Bool}) -> {Laws.value(p) == Laws.Draw{} : Laws.WDL}:
  Equal.trans(Laws.WDL, V.value(p), V.terminal(p), Laws.Draw{},
    V.at_cutoff(p, no_budget(100n, C.clock(p), limit)),
    cutoff_value(Nat.cmp(C.clock(p), 100n), Laws.in_check(p) && Laws.no_moves(Laws.moves(p)), limit))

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
  stopped = V.empty_live(QM.active(p), Laws.no_moves(Laws.moves(p)), empty)
  Equal.trans(Laws.WDL, V.value(p), V.terminal(p), Laws.Loss{}, V.inactive(Nat.sub(100n, C.clock(p)), p, stopped),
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
  stopped = V.empty_live(QM.active(p), empty, K.and_right(Bool.not(Laws.in_check(p)), empty, stale))
  Equal.trans(Laws.WDL, V.value(p), V.terminal(p), Laws.Draw{}, V.inactive(Nat.sub(100n, C.clock(p)), p, stopped),
    safe_value(Nat.is_lt(C.clock(p), 100n), Laws.in_check(p), empty, unchecked(Laws.in_check(p), empty, stale)))

def Laws.stalemate_draw(p, stale):
  stalemate_value(p, stale)

def invariant_value(+p: C.Position, +inv: Move.Invariant(p)) -> {Laws.value(p) == Laws.Draw{} : Laws.WDL}:
  inactive = V.no_extra(p, V.bare_inactive(p, inv))
  Equal.trans(Laws.WDL, V.value(p), V.terminal(p), Laws.Draw{}, V.inactive(Nat.sub(100n, C.clock(p)), p, inactive),
    safe_value(Nat.is_lt(C.clock(p), 100n), Laws.in_check(p), Laws.no_moves(Laws.moves(p)), no_check(p, inv)))

def drawn_children(+h: Nat, +xs: List<&2, C.MoveResult>, good: Move.GoodList(h, xs)) ->
    Drawn(~Laws.value, positions(xs)):
  match xs:
    case Nil{}: Unit{}
    case C.Played{_, +q, _} <> +tail:
      ((inv, clock), rest) = good
      (invariant_value(q, inv), drawn_children(h, tail, rest))

def best_draw(+xs: List<&2, C.MoveResult>, drawn: Drawn(~Laws.value, positions(xs)), live: {Laws.no_moves(xs) == False{} : Bool}) ->
    {Laws.best_child(~q => Laws.flip(Laws.value(q)), xs) == Laws.Draw{} : Laws.WDL}:
  match xs:
    case Nil{}: Empty.absurd({Laws.Loss{} == Laws.Draw{} : Laws.WDL}, Move.absurd_bool(Equal.sym(Bool, True{}, False{}, live)))
    case +head <> +tail:
      (one, rest) = drawn
      %Equal.sym(Laws.WDL, Laws.value(Laws.child(head)), Laws.Draw{}, one) :
        {List.foldl(~&2, ~C.MoveResult, ~Laws.WDL, ~v => m => Laws.better(v, Laws.flip(Laws.value(Laws.child(m)))), tail, Laws.better(Laws.Loss{}, Laws.flip(_))) == Laws.Draw{} : Laws.WDL}
      folded(~Laws.value, tail, Laws.Draw{}, {==}, rest)

def Laws.legal_moves_exact(p, m):
  Equal.trans(E.Rows, Laws.for_move(m, Laws.moves(p)), Laws.for_move(m, E.moves_to(p, 64n)), C.reference(p, m),
    Equal.cong(E.Rows, E.Rows, ms => Laws.for_move(m, ms), Laws.moves(p), E.moves_to(p, 64n), Fast.exact(p, 64n)), E.exact(p, m))

def optimal_kings(+p: C.Position, +inv: Move.Invariant(p), live: {Laws.no_moves(Laws.moves(p)) == False{} : Bool}) ->
    {Laws.value(p) == Laws.best_child(~q => Laws.flip(Laws.value(q)), Laws.moves(p)) : Laws.WDL}:
  good = good_suffix(~Laws.moves, ~q => m => Laws.legal_moves_exact(q, m), Laws.moves(p), [], p, inv, {==})
  %Equal.sym(Laws.WDL, Laws.value(p), Laws.Draw{}, invariant_value(p, inv)) :
    {_ == Laws.best_child(~q => Laws.flip(Laws.value(q)), Laws.moves(p)) : Laws.WDL}
  Equal.sym(Laws.WDL, Laws.best_child(~q => Laws.flip(Laws.value(q)), Laws.moves(p)), Laws.Draw{},
            best_draw(Laws.moves(p), drawn_children(C.clock(p), Laws.moves(p), good), live))

def next_exhausted(+l: Nat, +h: Nat, zero: {Nat.sub(l, h) == 0n : Nat}) ->
    {Nat.sub(l, 1n+h) == 0n : Nat}:
  match l h:
    case 0n _: {==}
    case 1n++n 0n: Empty.absurd({Nat.sub(1n+n, 1n+0n) == 0n : Nat}, succ_zero(n, zero))
    case 1n++n 1n++p: next_exhausted(n, p, zero)

def expired_child(+h: Nat, +r: C.MoveResult, step: QM.Step(h, r), next: {Nat.sub(100n, 1n+h) == 0n : Nat}) ->
    {Laws.value(Laws.child(r)) == Laws.Draw{} : Laws.WDL}:
  match step:
    case Inr{inv}: invariant_value(Laws.child(r), inv)
    case Inl{clock}:
      +q = Laws.child(r)
      zero = budget_at(q, h, 0n, clock, next)
      Laws.fifty_move_draw(q, exhausted(100n, C.clock(q), zero))

def expired_children(+h: Nat, +xs: E.Rows, all: QM.All(h, xs), +next: {Nat.sub(100n, 1n+h) == 0n : Nat}) ->
    Drawn(~Laws.value, positions(xs)):
  match xs:
    case Nil{}: Unit{}
    case +r <> +tail:
      (step, rest) = all
      (expired_child(h, r, step, next), expired_children(h, tail, rest, next))

def extra_steps(+p: C.Position, domain: QM.Domain(p)) -> QM.All(C.clock(p), Laws.moves(p)):
  %Equal.sym(E.Rows, Laws.moves(p), E.moves_to(p, 64n), Fast.exact(p, 64n)) : QM.All(C.clock(p), _)
  QM.steps(p, 64n, domain)

def three_man_layer(+f: Nat, +p: C.Position, +eq: {Nat.sub(100n, C.clock(p)) == f : Nat}, domain: QM.Domain(p),
                present: {QM.active(p) == True{} : Bool}, +live: {Laws.no_moves(Laws.moves(p)) == False{} : Bool}) ->
    {Laws.value(p) == Laws.best_child(~q => Laws.flip(Laws.value(q)), Laws.moves(p)) : Laws.WDL}:
  match f:
    case 0n:
      +h = C.clock(p)
      +xs = Laws.moves(p)
      drawn = expired_children(h, xs, extra_steps(p, domain), next_exhausted(100n, h, eq))
      Equal.trans(Laws.WDL, Laws.value(p), Laws.Draw{}, Laws.best_child(~q => Laws.flip(Laws.value(q)), xs),
        Laws.fifty_move_draw(p, exhausted(100n, h, eq)),
        Equal.sym(Laws.WDL, Laws.best_child(~q => Laws.flip(Laws.value(q)), xs), Laws.Draw{}, best_draw(xs, drawn, live)))
    case 1n++n:
      +h = C.clock(p)
      next = Pair.snd({Nat.is_lt(h, 100n) == True{} : Bool}, {Nat.sub(100n, 1n+h) == n : Nat}, budget_step(100n, h, n, eq))
      %Equal.sym(Nat, Nat.sub(100n, h), 1n+n, eq) :
        {V.at_depth(_, p) == Laws.best_child(~q => Laws.flip(Laws.value(q)), Laws.moves(p)) : Laws.WDL}
      Equal.trans(Laws.WDL, V.at_depth(1n+n, p), V.fold(n, Laws.moves(p), Laws.Loss{}),
        Laws.best_child(~q => Laws.flip(Laws.value(q)), Laws.moves(p)),
        V.at_live(p, n, V.has_moves(QM.active(p), Laws.no_moves(Laws.moves(p)), present, live)),
        V.best(n, h, Laws.moves(p), Laws.Loss{}, extra_steps(p, domain), next))

def extra_present(+board: C.Board, pieces: X.Sides(board)) -> {X.has_extra(board) == True{} : Bool}:
  (owner, one) = pieces
  X.present(board, owner, one)

def Laws.optimal_play(material, p, domain, below, live):
  match material p:
    case M.KvK{} C.Pos{+board, +white, +rights, +ep, +h}:
      (material_eq, valid) = domain
      +pos = {C.Pos{board, white, rights, ep, h} : C.Position}
      optimal_kings(pos, playable_invariant(pos, (material_eq, valid)), live)
    case M.KQvK{} C.Pos{+board, +white, +rights, +ep, +h}:
      (material_eq, _) = domain
      +pieces = X.from_class(X.Queen{}, board, material_eq)
      three_man_layer(Nat.sub(100n, h), C.Pos{board, white, rights, ep, h}, {==}, pieces, extra_present(board, pieces), live)
    case M.KBvK{} C.Pos{+board, +white, +rights, +ep, +h}:
      (material_eq, _) = domain
      +pieces = X.from_class(X.Bishop{}, board, material_eq)
      three_man_layer(Nat.sub(100n, h), C.Pos{board, white, rights, ep, h}, {==}, pieces, extra_present(board, pieces), live)
    case M.KNvK{} C.Pos{+board, +white, +rights, +ep, +h}:
      (material_eq, _) = domain
      +pieces = X.from_class(X.Knight{}, board, material_eq)
      three_man_layer(Nat.sub(100n, h), C.Pos{board, white, rights, ep, h}, {==}, pieces, extra_present(board, pieces), live)

def table_correct(make: @+prefix:U32 -> Layers.Table, +material: M.Supported, +p: C.Position, root: Laws.Root(M.class_for(material), p),
                  generated: @+piece:X.Extra -> @+q:C.Position -> Laws.Root(X.material(piece), q) ->
                    {QT.probe(piece, make(I.prefix(piece)), q) == Some{V.value(q)} : Maybe<Laws.WDL>}) ->
    {Laws.probe(build(make, material), p) == Some{Laws.value(p)} : Maybe<Laws.WDL>}:
  match material:
    case M.KvK{}:
      kvk_probe_correct(~Laws.moves, ~Laws.value, ~q => m => Laws.legal_moves_exact(q, m),
                        ~q => lim => Laws.fifty_move_draw(q, lim), ~q => stale => Laws.stalemate_draw(q, stale),
                        ~q => inv => below => live => optimal_kings(q, inv, live), p, root)
    case M.KQvK{}: generated(X.Queen{}, p, root)
    case M.KBvK{}: generated(X.Bishop{}, p, root)
    case M.KNvK{}: generated(X.Knight{}, p, root)

def Laws.tablebase_correct(material, p, root):
  table_correct(Layers.generate(20n, 100n, 0n), material, p, root, QT.correct)
