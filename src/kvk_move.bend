import Base
import ./bare_board.bend as B
import ./king_safety.bend as K
import ../laws/move_rules.bend as C

def contradiction(b: Bool) -> Type:
  match b:
    case False{}: Unit
    case True{}: Empty

def absurd_bool(bad: {False{} == True{} : Bool}) -> Empty:
  %bad : contradiction(_)
  Unit{}

def word_equal(+a: Word(32n), +b: Word(32n), +c: Cmp, +d: Cmp,
               fact: K.OrderFact(32n, a, b, c, d), eq: {Cmp.is_eq(c) == True{} : Bool}) ->
    {U32{a} == U32{b} : U32}:
  match c d:
    case LT{} _: Empty.absurd({U32{a} == U32{b} : U32}, absurd_bool(eq))
    case GT{} _: Empty.absurd({U32{a} == U32{b} : U32}, absurd_bool(eq))
    case EQ{} LT{}:
      match fact:
    case EQ{} GT{}:
      match fact:
    case EQ{} EQ{}:
      %fact : {U32{a} == U32{_} : U32}
      {==}

def eq_u32(+a: U32, +b: U32, eq: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{+x} U32{+y}: word_equal(x, y, Word.cmp(32n, x, y), Word.cmp(32n, y, x), K.word_order(32n, x, y), eq)

def is_false(+x: Bool, reject: {x == True{} : Bool} -> Empty) -> {x == False{} : Bool}:
  match x:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool}, reject({==}))

def subst_lt(+a: U32, +b: U32, two: {a == 2 : U32}, one: {b == 1 : U32},
             lt: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_lt(2, 1) == True{} : Bool}:
  %two : {U32.is_lt(_, 1) == True{} : Bool}
  %one : {U32.is_lt(a, _) == True{} : Bool}
  lt

def bad_lt(+a: U32, +b: U32, two: {a == 2 : U32}, one: {b == 1 : U32},
           lt: {U32.is_lt(a, b) == True{} : Bool}) -> Empty:
  absurd_bool(subst_lt(a, b, two, one, lt))

def not_two(+a: U32, +b: U32, +pick_b: Bool, chosen: {U32.is_lt(a, b) == pick_b : Bool},
            one: {Bool.pick(U32, pick_b, b, a) == 1 : U32}) -> {U32.is_eq(a, 2) == False{} : Bool}:
  match pick_b:
    case False{}:
      %Equal.sym(U32, a, 1, one) : {U32.is_eq(_, 2) == False{} : Bool}
      {==}
    case True{}: is_false(U32.is_eq(a, 2), e => bad_lt(a, b, eq_u32(a, 2, e), one, chosen))

def step_file(+a: U32, +b: U32, one: {U32.is_eq(U32.max(a, b), 1) == True{} : Bool}) ->
    {U32.is_eq(a, 2) == False{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      not_two(U32{x}, U32{y}, U32.is_lt(U32{x}, U32{y}), {==}, eq_u32(U32.max(U32{x}, U32{y}), 1, one))

def and_false(+x: Bool) -> {x && False{} == False{} : Bool}:
  match x:
    case True{}: {==}
    case False{}: {==}

def no_rook(+w: Bool, +c: C.Cell, b: B.BareCell(c)) -> {C.owns(~C.is_rook, w, c) == False{} : Bool}:
  match c:
    case C.Vacant{}: {==}
    case C.Man{+color, +k}:
      %Equal.sym(C.KindOfMan, k, C.King{}, B.king_id(k, b)) : {C.owns(~C.is_rook, w, C.Man{color, _}) == False{} : Bool}
      and_false(Bool.not(Bool.xor(color, w)))

def blocked(+x: Bool, y: Bool, z: Bool, t: Bool) -> {x && False{} && y && z && t == False{} : Bool}:
  match x:
    case True{}: {==}
    case False{}: {==}

def castle_without_rook(+board: C.Board, +rights: U32, +w: Bool, +a: U32, +b: U32, absent: {C.owns(~C.is_rook, w, C.at(board, C.castle_rook(a, b))) == False{} : Bool}) ->
    {C.castle(board, rights, w, a, b) == False{} : Bool}:
  +r = C.castle_rook(a, b)
  %Equal.sym(Bool, C.owns(~C.is_rook, w, C.at(board, r)), False{}, absent) :
    {U32.is_eq(a, C.choose(w, 4, 60)) && U32.is_eq(C.rank(a), C.rank(b)) &&
     U32.is_eq(C.delta(C.file(a), C.file(b)), 2) && C.has_right(rights, r) && _ &&
     C.clear(board, 0, a, r) && Bool.not(C.attacked(board, 64n, Bool.not(w), a)) &&
     Bool.not(C.attacked(board, 64n, Bool.not(w), ((a + b) / 2 : U32))) == False{} : Bool}
  blocked(U32.is_eq(a, C.choose(w, 4, 60)) && U32.is_eq(C.rank(a), C.rank(b)) &&
          U32.is_eq(C.delta(C.file(a), C.file(b)), 2) && C.has_right(rights, r),
          C.clear(board, 0, a, r), Bool.not(C.attacked(board, 64n, Bool.not(w), a)),
          Bool.not(C.attacked(board, 64n, Bool.not(w), ((a + b) / 2 : U32))))

def no_castle(+board: C.Board, +rights: U32, +w: Bool, +a: U32, +b: U32, bare: B.Bare(board)) ->
    {C.castle(board, rights, w, a, b) == False{} : Bool}:
  +r = C.castle_rook(a, b)
  castle_without_rook(board, rights, w, a, b, no_rook(w, C.at(board, r), B.lookup(board, U32.to_nat(r), bare)))

def only_step(+step: Bool, +castle: Bool, ok: {step || castle == True{} : Bool},
              no: {castle == False{} : Bool}) -> {step == True{} : Bool}:
  match step:
    case True{}: {==}
    case False{}:
      %no : {_ == True{} : Bool}
      ok

def king_not_king(+k: C.KindOfMan, eq: {k == C.King{} : C.KindOfMan},
                  bad: {Bool.not(C.is_king(k)) == True{} : Bool}) -> {False{} == True{} : Bool}:
  %eq : {Bool.not(C.is_king(_)) == True{} : Bool}
  bad

def vacant_target(+w: Bool, +c: C.Cell, bare: B.BareCell(c), ok: {C.target_ok(w, c) == True{} : Bool}) ->
    {c == C.Vacant{} : C.Cell}:
  match c:
    case C.Vacant{}: {==}
    case C.Man{+color, +k}:
      bad = K.and_right(Bool.xor(color, w), Bool.not(C.is_king(k)), ok)
      Empty.absurd({C.Man{color, k} == C.Vacant{} : C.Cell}, absurd_bool(king_not_king(k, B.king_id(k, bare), bad)))

def moved_bare(+board: C.Board, +w: Bool, +a: U32, +b: U32, +promo: U32, +bare: B.Bare(board),
               ordinary: {U32.is_eq(C.delta(C.file(a), C.file(b)), 2) == False{} : Bool},
               regular: {promo == 0 : U32}) -> B.Bare(C.after_piece(board, w, C.King{}, a, b, promo)):
  %Equal.sym(U32, promo, 0, regular) : B.Bare(C.after_piece(board, w, C.King{}, a, b, _))
  +after = C.put(C.put(board, a, C.Vacant{}), b, C.Man{w, C.King{}})
  %Equal.sym(Bool, U32.is_eq(C.delta(C.file(a), C.file(b)), 2), False{}, ordinary) :
    B.Bare(C.special_squares(after, w, a, b, _, False{}))
  B.write(C.put(board, a, C.Vacant{}), U32.to_nat(b), C.Man{w, C.King{}},
          B.write(board, U32.to_nat(a), C.Vacant{}, bare, Unit{}), Unit{})

def Invariant(+p: C.Position) -> Data:
  match p:
    case C.Pos{+board, w, _, _, _}:
      Sigma<&2, &2, B.Bare(board), _ => {C.king_safe(64n, board, Bool.not(w)) == True{} : Bool}>

def Good(+h: Nat, m: C.MoveResult) -> Data:
  match m:
    case C.Played{_, +p, _}: Sigma<&2, &2, Invariant(p), _ => {C.clock(p) == 1n+h : Nat}>

def GoodList(+h: Nat, xs: List<&2, C.MoveResult>) -> Data:
  match xs:
    case Nil{}: Unit
    case head <> tail: Sigma<&2, &2, Good(h, head), _ => GoodList(h, tail)>

# An occupied source yields either no row or the reference result. Inspect
# the acceptance flag once and use the same rule for any property of rows.
def accepted(-Claim: List<&2, C.MoveResult> -> Type,
             +row: C.MoveResult, +ok: Bool, empty: Claim([]),
             on_move: {ok == True{} : Bool} -> Claim([row])) ->
    Claim(C.accept(ok, row)):
  match ok:
    case False{}: empty
    case True{}: on_move({==})

def occupied(-Claim: List<&2, C.MoveResult> -> Type,
             +board: C.Board, +w: Bool, +rights: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +z: U32,
             +color: Bool, +k: C.KindOfMan, empty: Claim([]),
             on_move: {Bool.not(Bool.xor(w, color)) == True{} : Bool} ->
                      {C.target_ok(w, C.at(board, b)) == True{} : Bool} ->
                      {C.geometry(board, rights, w, ep, a, b, z, k) == True{} : Bool} ->
                      {C.king_safe(64n, C.after_piece(board, w, k, a, b, z), w) == True{} : Bool} ->
                      Claim([C.result(board, w, rights, h, a, b, z, k)])) ->
    Claim(C.candidate(board, w, rights, ep, h, a, b, z, C.Man{color, k})):
  +turn = Bool.not(Bool.xor(w, color))
  +target = C.target_ok(w, C.at(board, b))
  +geometry = C.geometry(board, rights, w, ep, a, b, z, k)
  +safe = C.king_safe(64n, C.after_piece(board, w, k, a, b, z), w)
  accepted(Claim, C.result(board, w, rights, h, a, b, z, k), turn && target && geometry && safe, empty,
    +ok => on_move(K.and_left(turn, target, K.and_left(turn && target, geometry, K.and_left(turn && target && geometry, safe, ok))),
                   K.and_right(turn, target, K.and_left(turn && target, geometry, K.and_left(turn && target && geometry, safe, ok))),
                   K.and_right(turn && target, geometry, K.and_left(turn && target && geometry, safe, ok)),
                   K.and_right(turn && target && geometry, safe, ok)))

def quiet_clock(+h: Nat, +c: C.Cell, vacant: {c == C.Vacant{} : C.Cell}) ->
    {C.next_clock(h, Bool.not(C.vacant(c))) == 1n+h : Nat}:
  %Equal.sym(C.Cell, c, C.Vacant{}, vacant) : {C.next_clock(h, Bool.not(C.vacant(_))) == 1n+h : Nat}
  {==}

def next_safe(+board: C.Board, +w: Bool, safe: {C.king_safe(64n, board, w) == True{} : Bool}) ->
    {C.king_safe(64n, board, Bool.not(Bool.not(w))) == True{} : Bool}:
  %Equal.sym(Bool, Bool.not(Bool.not(w)), w, K.double_not(w)) : {C.king_safe(64n, board, _) == True{} : Bool}
  safe

# Read both conjuncts of king geometry in one symbolic step.
def separate(-Claim: Type, +a: Bool, +b: Bool, +both: {a && b == True{} : Bool},
             use: {a == True{} : Bool} -> {b == True{} : Bool} -> Claim) -> Claim:
  use(K.and_left(a, b, both), K.and_right(a, b, both))

def king_geometry(-Claim: Type, +board: C.Board, +rights: U32, +w: Bool, +ep: U32, +a: U32, +b: U32, +promo: U32,
                  ok: {C.geometry(board, rights, w, ep, a, b, promo, C.King{}) == True{} : Bool},
                  use: {U32.is_eq(promo, 0) == True{} : Bool} ->
                       {K.attacks(a, b) || C.castle(board, rights, w, a, b) == True{} : Bool} -> Claim) -> Claim:
  separate(Claim, U32.is_eq(promo, 0), K.attacks(a, b) || C.castle(board, rights, w, a, b), ok, use)

def king_result_good(+board: C.Board, +w: Bool, +rights: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +promo: U32,
                     +bare: B.Bare(board), occupied_ok: {C.target_ok(w, C.at(board, b)) == True{} : Bool},
                     +geometry: {C.geometry(board, rights, w, ep, a, b, promo, C.King{}) == True{} : Bool},
                     safe: {C.king_safe(64n, C.after_piece(board, w, C.King{}, a, b, promo), w) == True{} : Bool}) ->
    Good(h, C.result(board, w, rights, h, a, b, promo, C.King{})):
  +step = K.attacks(a, b)
  +castle = C.castle(board, rights, w, a, b)
  king_geometry(Good(h, C.result(board, w, rights, h, a, b, promo, C.King{})), board, rights, w, ep, a, b, promo, geometry,
    zero_promo => step_or_castle =>
      regular = eq_u32(promo, 0, zero_promo)
      legal_step = only_step(step, castle, step_or_castle, no_castle(board, rights, w, a, b, bare))
      ordinary = step_file(C.delta(C.file(a), C.file(b)), C.delta(C.rank(a), C.rank(b)), legal_step)
      vacant = vacant_target(w, C.at(board, b), B.lookup(board, U32.to_nat(b), bare), occupied_ok)
      after_bare = moved_bare(board, w, a, b, promo, bare, ordinary, regular)
      ((after_bare, next_safe(C.after_piece(board, w, C.King{}, a, b, promo), w, safe)), quiet_clock(h, C.at(board, b), vacant)))

def king_candidate(+board: C.Board, +w: Bool, +rights: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +promo: U32,
                   +color: Bool, bare: B.Bare(board)) -> GoodList(h, C.candidate(board, w, rights, ep, h, a, b, promo, C.Man{color, C.King{}})):
  occupied(xs => GoodList(h, xs), board, w, rights, ep, h, a, b, promo, color, C.King{}, Unit{},
           _ => target => geometry => safe => (king_result_good(board, w, rights, ep, h, a, b, promo, bare, target, geometry, safe), Unit{}))

def candidate_good(+board: C.Board, +w: Bool, +rights: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +promo: U32,
                   +c: C.Cell, bare: B.Bare(board), piece: B.BareCell(c)) ->
    GoodList(h, C.candidate(board, w, rights, ep, h, a, b, promo, c)):
  match c:
    case C.Vacant{}: Unit{}
    case C.Man{+color, +k}:
      %Equal.sym(C.KindOfMan, k, C.King{}, B.king_id(k, piece)) :
        GoodList(h, C.candidate(board, w, rights, ep, h, a, b, promo, C.Man{color, _}))
      king_candidate(board, w, rights, ep, h, a, b, promo, color, bare)

def on_board_good(+ok: Bool, +board: C.Board, +w: Bool, +rights: U32, +ep: U32, +h: Nat, +a: U32, +b: U32,
                  +promo: U32, +bare: B.Bare(board)) -> GoodList(h, C.on_board(ok, board, w, rights, ep, h, a, b, promo)):
  match ok:
    case False{}: Unit{}
    case True{}: candidate_good(board, w, rights, ep, h, a, b, promo, C.at(board, a), bare, B.lookup(board, U32.to_nat(a), bare))

def reference_good(+p: C.Position, +m: C.Move, inv: Invariant(p)) -> GoodList(C.clock(p), C.reference(p, m)):
  match p m:
    case C.Pos{+board, w, rights, ep, h} C.Step{+a, +b, promo}:
      (bare, safe) = inv
      on_board_good((a < 64 : U32) && (b < 64 : U32), board, w, rights, ep, h, a, b, promo, bare)
