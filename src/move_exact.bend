import Base
import ../laws/move_rules.bend as C
import ../laws/laws.bend as L
import ./move_range.bend as R
import ./king_safety.bend as K
import ./kvk_move.bend as M

def Rows() -> Data: List<&2, C.MoveResult>

def gate(ok: Bool, xs: Rows) -> Rows:
  match ok:
    case True{}: xs
    case False{}: []

def append(xs: Rows, ys: Rows) -> Rows:
  List.append(&2, C.MoveResult, xs, ys)

def keep_append(+head: C.MoveResult, +a: Rows, +b: Rows, +ok: Bool) ->
    {List.filter.put(C.MoveResult, head, append(a, b), ok) == append(List.filter.put(C.MoveResult, head, a, ok), b) : Rows}:
  match ok:
    case False{}: {==}
    case True{}: {==}

def distribute(+q: C.Move, +xs: Rows, +ys: Rows) ->
    {L.for_move(q, append(xs, ys)) == append(L.for_move(q, xs), L.for_move(q, ys)) : Rows}:
  match xs:
    case Nil{}: {==}
    case +head <> +tail:
      +ok = C.same(q, L.move_of(head))
      %Equal.sym(Rows, L.for_move(q, append(tail, ys)), append(L.for_move(q, tail), L.for_move(q, ys)), distribute(q, tail, ys)) :
        {List.filter.put(C.MoveResult, head, _, ok) == append(L.for_move(q, head <> tail), L.for_move(q, ys)) : Rows}
      keep_append(head, L.for_move(q, tail), L.for_move(q, ys), ok)

def end_empty(+xs: Rows) -> {append(xs, []) == xs : Rows}:
  match xs:
    case Nil{}: {==}
    case +head <> +tail:
      %Equal.sym(Rows, append(tail, []), tail, end_empty(tail)) : {head <> _ == head <> tail : Rows}
      {==}

def partition(+c: Cmp, +d: Cmp, +xs: Rows, next: {R.adjacent(c, d) == True{} : Bool}) ->
    {append(gate(Cmp.is_eq(c), xs), gate(Cmp.is_lt(c), xs)) == gate(Cmp.is_lt(d), xs) : Rows}:
  match c d:
    case LT{} LT{}: {==}
    case EQ{} LT{}: end_empty(xs)
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}
    case LT{} EQ{}: Empty.absurd({append(gate(Cmp.is_eq(LT{}), xs), gate(Cmp.is_lt(LT{}), xs)) == gate(Cmp.is_lt(EQ{}), xs) : Rows}, M.absurd_bool(next))
    case LT{} GT{}: Empty.absurd({append(gate(Cmp.is_eq(LT{}), xs), gate(Cmp.is_lt(LT{}), xs)) == gate(Cmp.is_lt(GT{}), xs) : Rows}, M.absurd_bool(next))
    case EQ{} EQ{}: Empty.absurd({append(gate(Cmp.is_eq(EQ{}), xs), gate(Cmp.is_lt(EQ{}), xs)) == gate(Cmp.is_lt(EQ{}), xs) : Rows}, M.absurd_bool(next))
    case EQ{} GT{}: Empty.absurd({append(gate(Cmp.is_eq(EQ{}), xs), gate(Cmp.is_lt(EQ{}), xs)) == gate(Cmp.is_lt(GT{}), xs) : Rows}, M.absurd_bool(next))
    case GT{} LT{}: Empty.absurd({append(gate(Cmp.is_eq(GT{}), xs), gate(Cmp.is_lt(GT{}), xs)) == gate(Cmp.is_lt(LT{}), xs) : Rows}, M.absurd_bool(next))

def merge(+q: C.Move, +x: U32, +i: U32, +row: Rows, +tail: Rows, +xs: Rows,
          ok: {R.can_inc(i) == True{} : Bool},
          one: {L.for_move(q, row) == gate(U32.is_eq(x, i), xs) : Rows},
          rest: {L.for_move(q, tail) == gate(U32.is_lt(x, i), xs) : Rows}) ->
    {L.for_move(q, append(row, tail)) == gate(U32.is_lt(x, U32.inc(i)), xs) : Rows}:
  %Equal.sym(Rows, L.for_move(q, append(row, tail)), append(L.for_move(q, row), L.for_move(q, tail)), distribute(q, row, tail)) :
    {_ == gate(U32.is_lt(x, U32.inc(i)), xs) : Rows}
  %Equal.sym(Rows, L.for_move(q, row), gate(U32.is_eq(x, i), xs), one) :
    {append(_, L.for_move(q, tail)) == gate(U32.is_lt(x, U32.inc(i)), xs) : Rows}
  %Equal.sym(Rows, L.for_move(q, tail), gate(U32.is_lt(x, i), xs), rest) :
    {append(gate(U32.is_eq(x, i), xs), _) == gate(U32.is_lt(x, U32.inc(i)), xs) : Rows}
  partition(U32.cmp(x, i), U32.cmp(x, U32.inc(i)), xs, R.step(x, i, ok))

def start(+x: U32, +xs: Rows) -> {[] == gate(U32.is_lt(x, 0), xs) : Rows}:
  %Equal.sym(Bool, U32.is_lt(x, 0), False{}, R.nonnegative(x)) : {[] == gate(_, xs) : Rows}
  {==}

# All source and destination squares, and all five promotion encodings.
# The reference decides legality and constructs the complete successor.
def promotions(+p: C.Position, +src: U32, +dst: U32, n: Nat) -> List<&2, C.MoveResult>:
  match n:
    case 0n: []
    case 1n++i:
      List.append(&2, C.MoveResult, C.reference(p, C.Step{src, dst, U32.from_nat(i)}), promotions(p, src, dst, i))

def destinations(+p: C.Position, +src: U32, n: Nat) -> List<&2, C.MoveResult>:
  match n:
    case 0n: []
    case 1n++i:
      List.append(&2, C.MoveResult, promotions(p, src, U32.from_nat(i), 5n), destinations(p, src, i))

def sources(+p: C.Position, n: Nat) -> List<&2, C.MoveResult>:
  match n:
    case 0n: []
    case 1n++i:
      List.append(&2, C.MoveResult, destinations(p, U32.from_nat(i), 64n), sources(p, i))


def gate_nil(+ok: Bool) -> {[] == gate(ok, []) : Rows}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def under_five(+c: Cmp, +d: Cmp, le: {Cmp.is_le(c) == True{} : Bool}, next: {R.adjacent(c, d) == True{} : Bool}) ->
    {Cmp.is_lt(d) == True{} : Bool}:
  match c d:
    case LT{} LT{}: {==}
    case LT{} EQ{}: next
    case LT{} GT{}: next
    case EQ{} LT{}: {==}
    case EQ{} EQ{}: next
    case EQ{} GT{}: next
    case GT{} LT{}: {==}
    case GT{} EQ{}: le
    case GT{} GT{}: le

def zero_code(+z: U32, zero: {U32.is_eq(z, 0) == True{} : Bool}) -> {U32.is_lt(z, 5) == True{} : Bool}:
  %Equal.sym(U32, z, 0, M.eq_u32(z, 0, zero)) : {U32.is_lt(_, 5) == True{} : Bool}
  {==}

def normal_code(+z: U32, +allowed: Bool, ok: {U32.is_eq(z, 0) && allowed == True{} : Bool}) ->
    {U32.is_lt(z, 5) == True{} : Bool}:
  zero_code(z, K.and_left(U32.is_eq(z, 0), allowed, ok))

def geometry_bound(+board: C.Board, +rights: U32, +w: Bool, +ep: U32, +a: U32, +b: U32,
                   +z: U32, +k: C.KindOfMan, ok: {C.geometry(board, rights, w, ep, a, b, z, k) == True{} : Bool}) ->
    {U32.is_lt(z, 5) == True{} : Bool}:
  match k:
    case C.Pawn{}:
      +promotion = Bool.not(Bool.xor(U32.is_eq(C.rank(b), C.choose(w, 7, 0)), U32.is_ne(z, 0)))
      +le = U32.is_le(z, 4)
      pair = K.and_left(promotion && le, C.pawn_step(board, w, ep, a, b), ok)
      under_five(U32.cmp(z, 4), U32.cmp(z, 5), K.and_right(promotion, le, pair), R.step(z, 4, {==}))
    case C.King{}:
      M.king_geometry({U32.is_lt(z, 5) == True{} : Bool}, board, rights, w, ep, a, b, z, ok,
        zero => _ => zero_code(z, zero))
    case C.Bishop{}: normal_code(z, C.attacks_from(board, w, C.Bishop{}, a, b), ok)
    case C.Knight{}: normal_code(z, C.attacks_from(board, w, C.Knight{}, a, b), ok)
    case C.Rook{}: normal_code(z, C.attacks_from(board, w, C.Rook{}, a, b), ok)
    case C.Queen{}: normal_code(z, C.attacks_from(board, w, C.Queen{}, a, b), ok)

# Every row returned by the chess reference has its candidate's key and a
# representable promotion. Prove both facts together, at the acceptance step.
def valid_promotion(m: C.Move) -> Bool:
  match m:
    case C.Step{_, _, z}: U32.is_lt(z, 5)

def ValidRows(+m: C.Move, xs: Rows) -> Data:
  match xs:
    case Nil{}: Unit
    case +r <> tail:
      Sigma<&2, &2, {L.move_of(r) == m : C.Move}, _ => Sigma<&2, &2, {valid_promotion(m) == True{} : Bool}, _ => ValidRows(m, tail)>>

def candidate_rows(+board: C.Board, +w: Bool, +rights: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +z: U32, +c: C.Cell) ->
    ValidRows(C.Step{a, b, z}, C.candidate(board, w, rights, ep, h, a, b, z, c)):
  match c:
    case C.Vacant{}: Unit{}
    case C.Man{+color, +k}:
      M.occupied(xs => ValidRows(C.Step{a, b, z}, xs), board, w, rights, ep, h, a, b, z, color, k, Unit{},
        _ => target => geometry => safe => ({==}, geometry_bound(board, rights, w, ep, a, b, z, k, geometry), Unit{}))

def board_rows(+ok: Bool, +board: C.Board, +w: Bool, +rights: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +z: U32) ->
    ValidRows(C.Step{a, b, z}, C.on_board(ok, board, w, rights, ep, h, a, b, z)):
  match ok:
    case False{}: Unit{}
    case True{}: candidate_rows(board, w, rights, ep, h, a, b, z, C.at(board, a))

def reference_rows(+p: C.Position, +m: C.Move) -> ValidRows(m, C.reference(p, m)):
  match p m:
    case C.Pos{+board, +w, +rights, +ep, +h} C.Step{+a, +b, +z}:
      board_rows(U32.is_lt(a, 64) && U32.is_lt(b, 64), board, w, rights, ep, h, a, b, z)

def gate_cons(+ok: Bool, +r: C.MoveResult, +tail: Rows) ->
    {List.filter.put(C.MoveResult, r, gate(ok, tail), ok) == gate(ok, r <> tail) : Rows}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def filter_rows(+q: C.Move, +m: C.Move, +xs: Rows, valid: ValidRows(m, xs)) ->
    {L.for_move(q, xs) == gate(C.same(q, m), xs) : Rows}:
  match xs:
    case Nil{}: gate_nil(C.same(q, m))
    case +r <> +tail:
      (key, promo, rest) = valid
      +ok = C.same(q, m)
      %Equal.sym(C.Move, L.move_of(r), m, key) :
        {List.filter.put(C.MoveResult, r, L.for_move(q, tail), C.same(q, _)) == gate(ok, r <> tail) : Rows}
      %Equal.sym(Rows, L.for_move(q, tail), gate(ok, tail), filter_rows(q, m, tail, rest)) :
        {List.filter.put(C.MoveResult, r, _, ok) == gate(ok, r <> tail) : Rows}
      gate_cons(ok, r, tail)

def tag(+p: C.Position, +q: C.Move, +m: C.Move) ->
    {L.for_move(q, C.reference(p, m)) == gate(C.same(q, m), C.reference(p, m)) : Rows}:
  filter_rows(q, m, C.reference(p, m), reference_rows(p, m))

def promo_bound(+m: C.Move, +xs: Rows, valid: ValidRows(m, xs)) ->
    {gate(valid_promotion(m), xs) == xs : Rows}:
  match xs:
    case Nil{}: Equal.sym(Rows, [], gate(valid_promotion(m), []), gate_nil(valid_promotion(m)))
    case +head <> +tail:
      (key, promo, rest) = valid
      %Equal.sym(Bool, valid_promotion(m), True{}, promo) : {gate(_, head <> tail) == head <> tail : Rows}
      {==}

def identical(+q: C.Move, +m: C.Move, +yes: {C.same(q, m) == True{} : Bool}) -> {q == m : C.Move}:
  match q m:
    case C.Step{+x, +y, +z} C.Step{+a, +b, +k}:
      +ex = U32.is_eq(x, a)
      +ey = U32.is_eq(y, b)
      +ez = U32.is_eq(z, k)
      +xy = K.and_left(ex && ey, ez, yes)
      %M.eq_u32(x, a, K.and_left(ex, ey, xy)) : {C.Step{x, y, z} == C.Step{_, b, k} : C.Move}
      %M.eq_u32(y, b, K.and_right(ex, ey, xy)) : {C.Step{x, y, z} == C.Step{x, _, k} : C.Move}
      %M.eq_u32(z, k, K.and_right(ex && ey, ez, yes)) : {C.Step{x, y, z} == C.Step{x, y, _} : C.Move}
      {==}

def replace_tag(+p: C.Position, +q: C.Move, +m: C.Move, +same: Bool, eq: {C.same(q, m) == same : Bool}) ->
    {gate(same, C.reference(p, m)) == gate(same, C.reference(p, q)) : Rows}:
  match same:
    case False{}: {==}
    case True{}:
      %identical(q, m, eq) : {C.reference(p, _) == C.reference(p, q) : Rows}
      {==}

def gates(+x: Bool, +y: Bool, +z: Bool, +rows: Rows) ->
    {gate(x && y && z, rows) == gate(z, gate(y, gate(x, rows))) : Rows}:
  match x y z:
    case False{} False{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

def leaf(+p: C.Position, +x: U32, +y: U32, +z: U32, +a: U32, +b: U32, +k: U32) ->
    {L.for_move(C.Step{x, y, z}, C.reference(p, C.Step{a, b, k})) ==
     gate(U32.is_eq(z, k), gate(U32.is_eq(y, b), gate(U32.is_eq(x, a), C.reference(p, C.Step{x, y, z})))) : Rows}:
  +q = {C.Step{x, y, z} : C.Move}
  +m = {C.Step{a, b, k} : C.Move}
  +target = gate(U32.is_eq(z, k), gate(U32.is_eq(y, b), gate(U32.is_eq(x, a), C.reference(p, q))))
  %Equal.sym(Rows, L.for_move(q, C.reference(p, m)), gate(C.same(q, m), C.reference(p, m)), tag(p, q, m)) : {_ == target : Rows}
  %Equal.sym(Rows, gate(C.same(q, m), C.reference(p, m)), gate(C.same(q, m), C.reference(p, q)), replace_tag(p, q, m, C.same(q, m), {==})) : {_ == target : Rows}
  gates(U32.is_eq(x, a), U32.is_eq(y, b), U32.is_eq(z, k), C.reference(p, q))

def rotate(+a: Bool, +b: Bool, +c: Bool, +xs: Rows) -> {gate(a, gate(b, gate(c, xs))) == gate(b, gate(c, gate(a, xs))) : Rows}:
  match a b c:
    case False{} False{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

def swap(+a: Bool, +b: Bool, +xs: Rows) -> {gate(a, gate(b, xs)) == gate(b, gate(a, xs)) : Rows}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def promos_exact(+p: C.Position, +x: U32, +y: U32, +z: U32, +a: U32, +b: U32, +n: Nat, +fits: {R.fits(n) == True{} : Bool}) ->
    {L.for_move(C.Step{x, y, z}, promotions(p, a, b, n)) ==
     gate(U32.is_lt(z, U32.from_nat(n)), gate(U32.is_eq(y, b), gate(U32.is_eq(x, a), C.reference(p, C.Step{x, y, z})))) : Rows}:
  match n:
    case 0n: start(z, gate(U32.is_eq(y, b), gate(U32.is_eq(x, a), C.reference(p, C.Step{x, y, z}))))
    case 1n++i:
      +q = {C.Step{x, y, z} : C.Move}
      +k = U32.from_nat(i)
      merge(q, z, k, C.reference(p, C.Step{a, b, k}), promotions(p, a, b, i),
            gate(U32.is_eq(y, b), gate(U32.is_eq(x, a), C.reference(p, q))),
            K.and_left(R.can_inc(k), R.fits(i), fits), leaf(p, x, y, z, a, b, k),
            promos_exact(p, x, y, z, a, b, i, K.and_right(R.can_inc(k), R.fits(i), fits)))

def promos_row(+p: C.Position, +x: U32, +y: U32, +z: U32, +a: U32, +b: U32) ->
    {L.for_move(C.Step{x, y, z}, promotions(p, a, b, 5n)) ==
     gate(U32.is_eq(y, b), gate(U32.is_eq(x, a), gate(U32.is_lt(z, 5), C.reference(p, C.Step{x, y, z})))) : Rows}:
  +q = {C.Step{x, y, z} : C.Move}
  +r = C.reference(p, q)
  +u = U32.is_lt(z, 5)
  +v = U32.is_eq(y, b)
  +w = U32.is_eq(x, a)
  %Equal.sym(Rows, L.for_move(q, promotions(p, a, b, 5n)), gate(u, gate(v, gate(w, r))),
             promos_exact(p, x, y, z, a, b, 5n, {==})) : {_ == gate(v, gate(w, gate(u, r))) : Rows}
  rotate(u, v, w, r)

def dests_exact(+p: C.Position, +x: U32, +y: U32, +z: U32, +a: U32, +n: Nat, +fits: {R.fits(n) == True{} : Bool}) ->
    {L.for_move(C.Step{x, y, z}, destinations(p, a, n)) ==
     gate(U32.is_lt(y, U32.from_nat(n)), gate(U32.is_eq(x, a), gate(U32.is_lt(z, 5), C.reference(p, C.Step{x, y, z})))) : Rows}:
  match n:
    case 0n: start(y, gate(U32.is_eq(x, a), gate(U32.is_lt(z, 5), C.reference(p, C.Step{x, y, z}))))
    case 1n++i:
      +q = {C.Step{x, y, z} : C.Move}
      +b = U32.from_nat(i)
      merge(q, y, b, promotions(p, a, b, 5n), destinations(p, a, i), gate(U32.is_eq(x, a), gate(U32.is_lt(z, 5), C.reference(p, q))),
            K.and_left(R.can_inc(b), R.fits(i), fits), promos_row(p, x, y, z, a, b),
            dests_exact(p, x, y, z, a, i, K.and_right(R.can_inc(b), R.fits(i), fits)))

def dests_row(+p: C.Position, +x: U32, +y: U32, +z: U32, +a: U32) ->
    {L.for_move(C.Step{x, y, z}, destinations(p, a, 64n)) ==
     gate(U32.is_eq(x, a), gate(U32.is_lt(y, 64), gate(U32.is_lt(z, 5), C.reference(p, C.Step{x, y, z})))) : Rows}:
  +q = {C.Step{x, y, z} : C.Move}
  +r = gate(U32.is_lt(z, 5), C.reference(p, q))
  +u = U32.is_lt(y, 64)
  +v = U32.is_eq(x, a)
  %Equal.sym(Rows, L.for_move(q, destinations(p, a, 64n)), gate(u, gate(v, r)),
             dests_exact(p, x, y, z, a, 64n, {==})) : {_ == gate(v, gate(u, r)) : Rows}
  swap(u, v, r)

def sources_exact(+p: C.Position, +x: U32, +y: U32, +z: U32, +n: Nat, +fits: {R.fits(n) == True{} : Bool}) ->
    {L.for_move(C.Step{x, y, z}, sources(p, n)) ==
     gate(U32.is_lt(x, U32.from_nat(n)), gate(U32.is_lt(y, 64), gate(U32.is_lt(z, 5), C.reference(p, C.Step{x, y, z})))) : Rows}:
  match n:
    case 0n: start(x, gate(U32.is_lt(y, 64), gate(U32.is_lt(z, 5), C.reference(p, C.Step{x, y, z}))))
    case 1n++i:
      +q = {C.Step{x, y, z} : C.Move}
      +a = U32.from_nat(i)
      merge(q, x, a, destinations(p, a, 64n), sources(p, i), gate(U32.is_lt(y, 64), gate(U32.is_lt(z, 5), C.reference(p, q))),
            K.and_left(R.can_inc(a), R.fits(i), fits), dests_row(p, x, y, z, a),
            sources_exact(p, x, y, z, i, K.and_right(R.can_inc(a), R.fits(i), fits)))

def bounds(+src_ok: Bool, +dst_ok: Bool, +board: C.Board, +w: Bool, +rights: U32, +ep: U32, +h: Nat,
           +a: U32, +b: U32, +z: U32) ->
    {gate(src_ok, gate(dst_ok, gate(U32.is_lt(z, 5), C.on_board(src_ok && dst_ok, board, w, rights, ep, h, a, b, z)))) ==
     C.on_board(src_ok && dst_ok, board, w, rights, ep, h, a, b, z) : Rows}:
  match src_ok dst_ok:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      +row = C.candidate(board, w, rights, ep, h, a, b, z, C.at(board, a))
      promo_bound(C.Step{a, b, z}, row, candidate_rows(board, w, rights, ep, h, a, b, z, C.at(board, a)))

# Keep the position and source limit symbolic when checking enumeration.
def moves_to(p: C.Position, limit: Nat) -> Rows:
  match p:
    case C.Pos{board, w, rights, ep, clock}: sources(C.Pos{board, w, rights, ep, clock}, limit)

def moves_to_exact(+p: C.Position, +x: U32, +y: U32, +z: U32, +n: Nat, fits: {R.fits(n) == True{} : Bool}) ->
    {L.for_move(C.Step{x, y, z}, moves_to(p, n)) ==
     gate(U32.is_lt(x, U32.from_nat(n)), gate(U32.is_lt(y, 64), gate(U32.is_lt(z, 5), C.reference(p, C.Step{x, y, z})))) : Rows}:
  match p:
    case C.Pos{+board, +w, +rights, +ep, +clock}:
      sources_exact(C.Pos{board, w, rights, ep, clock}, x, y, z, n, fits)

def reference_bounds(+p: C.Position, +a: U32, +b: U32, +z: U32) ->
    {gate(U32.is_lt(a, 64), gate(U32.is_lt(b, 64), gate(U32.is_lt(z, 5), C.reference(p, C.Step{a, b, z})))) ==
     C.reference(p, C.Step{a, b, z}) : Rows}:
  match p:
    case C.Pos{+board, +w, +rights, +ep, +clock}:
      bounds(U32.is_lt(a, 64), U32.is_lt(b, 64), board, w, rights, ep, clock, a, b, z)

def exact(+p: C.Position, +m: C.Move) -> {L.for_move(m, moves_to(p, 64n)) == C.reference(p, m) : Rows}:
  match m:
    case C.Step{+a, +b, +z}:
      +q = {C.Step{a, b, z} : C.Move}
      +r = C.reference(p, q)
      Equal.trans(Rows, L.for_move(q, moves_to(p, 64n)), gate(U32.is_lt(a, 64), gate(U32.is_lt(b, 64), gate(U32.is_lt(z, 5), r))), r,
                  moves_to_exact(p, a, b, z, 64n, {==}), reference_bounds(p, a, b, z))
