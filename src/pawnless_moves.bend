import Base
import ../laws/move_rules.bend as C
import ./material_weight.bend as W
import ./kvk_move.bend as Move
import ./king_safety.bend as K
import ./move_exact.bend as E
import ./three_man_moves_fast.bend as Fast

def charge(capture: Bool, n: Nat) -> Nat:
  match capture:
    case False{}: n
    case True{}: 1n+n

def Step(+h: Nat, +limit: Nat, row: C.MoveResult) -> Data:
  match row:
    case C.Played{_, +q, +zero}:
      Sigma<&2, &2, W.Le(charge(zero, W.pieces(q)), limit), _ => {C.clock(q) == C.next_clock(h, zero) : Nat}>

def different(-tag: C.Cell -> Bool, -a: C.Cell, -b: C.Cell,
              no: {tag(a) == False{} : Bool}, yes: {tag(b) == True{} : Bool}, same: {a == b : C.Cell}) -> Empty:
  Move.absurd_bool(Equal.trans(Bool, False{}, tag(a), True{}, Equal.sym(Bool, tag(a), False{}, no),
    Equal.trans(Bool, tag(a), tag(b), True{}, Equal.cong(C.Cell, Bool, tag, a, b, same), yes)))

def home_target(+w: Bool, +color: Bool, +k: C.KindOfMan, turn: {Bool.not(Bool.xor(w, color)) == True{} : Bool}) ->
    {C.target_ok(w, C.Man{color, k}) == False{} : Bool}:
  match w color:
    case True{} True{}: {==}
    case False{} False{}: {==}
    case True{} False{}: Empty.absurd({C.target_ok(True{}, C.Man{False{}, k}) == False{} : Bool}, Move.absurd_bool(turn))
    case False{} True{}: Empty.absurd({C.target_ok(False{}, C.Man{True{}, k}) == False{} : Bool}, Move.absurd_bool(turn))

def target_no_rook(+w: Bool, +c: C.Cell, ok: {C.target_ok(w, c) == True{} : Bool}) ->
    {C.owns(~C.is_rook, w, c) == False{} : Bool}:
  match w c:
    case _ C.Vacant{}: {==}
    case True{} C.Man{False{}, _}: {==}
    case False{} C.Man{True{}, _}: {==}
    case True{} C.Man{True{}, +k}: Empty.absurd({C.owns(~C.is_rook, True{}, C.Man{True{}, k}) == False{} : Bool}, Move.absurd_bool(ok))
    case False{} C.Man{False{}, +k}: Empty.absurd({C.owns(~C.is_rook, False{}, C.Man{False{}, k}) == False{} : Bool}, Move.absurd_bool(ok))

def rook_kind(+k: C.KindOfMan, yes: {C.is_rook(k) == True{} : Bool}) -> {W.kind(k) == 1n : Nat}:
  match k:
    case C.King{}: Empty.absurd({0n == 1n : Nat}, Move.absurd_bool(yes))
    case C.Pawn{}: Empty.absurd({3n == 1n : Nat}, Move.absurd_bool(yes))
    case C.Queen{}: {==}
    case C.Bishop{}: {==}
    case C.Knight{}: {==}
    case C.Rook{}: {==}

def rook_weight(+w: Bool, +c: C.Cell, yes: {C.owns(~C.is_rook, w, c) == True{} : Bool}) -> {W.weight(c) == 1n : Nat}:
  match c:
    case C.Vacant{}: Empty.absurd({0n == 1n : Nat}, Move.absurd_bool(yes))
    case C.Man{+color, +k}: rook_kind(k, K.and_right(Bool.not(Bool.xor(color, w)), C.is_rook(k), yes))

def rook_shift(+board: C.Board, +r: Nat, +mid: Nat, +w: Bool, yes: {W.weight(W.cell(board, r)) == 1n : Nat}) ->
    W.Le(W.board(W.set(W.set(board, r, C.Vacant{}), mid, C.Man{w, C.Rook{}})), W.board(board)):
  +lift = W.set(board, r, C.Vacant{})
  +old = W.weight(W.cell(lift, mid))
  +after = W.board(W.set(lift, mid, C.Man{w, C.Rook{}}))
  placed = W.trans(after, Nat.add(old, after), 1n+W.board(lift), W.allowance(old, after), W.write(lift, mid, C.Man{w, C.Rook{}}))
  removed = W.write(board, r, C.Vacant{})
  bound = W.lower(Nat.add(W.weight(W.cell(board, r)), W.board(lift)), 1n+W.board(lift), W.board(board),
    Equal.cong(Nat, Nat, n => Nat.add(n, W.board(lift)), W.weight(W.cell(board, r)), 1n, yes), removed)
  W.trans(after, 1n+W.board(lift), W.board(board), placed, bound)

def required_rook(+board: C.Board, +rights: U32, +w: Bool, +a: U32, +b: U32, +present: Bool,
                  eq: {C.owns(~C.is_rook, w, C.at(board, C.castle_rook(a, b))) == present : Bool},
                  path: {K.attacks(a, b) || C.castle(board, rights, w, a, b) == True{} : Bool},
                  two: {U32.is_eq(C.delta(C.file(a), C.file(b)), 2) == True{} : Bool}) -> {present == True{} : Bool}:
  match present:
    case True{}: {==}
    case False{}:
      step = Move.only_step(K.attacks(a, b), C.castle(board, rights, w, a, b), path, Move.castle_without_rook(board, rights, w, a, b, eq))
      one = Move.step_file(C.delta(C.file(a), C.file(b)), C.delta(C.rank(a), C.rank(b)), step)
      Equal.trans(Bool, False{}, U32.is_eq(C.delta(C.file(a), C.file(b)), 2), True{},
        Equal.sym(Bool, U32.is_eq(C.delta(C.file(a), C.file(b)), 2), False{}, one), two)

# Moving the king to its destination leaves its castling rook in place.
# Both writes target cells known not to contain a rook of the moving side.
def castle_weight(+board: C.Board, +w: Bool, +a: U32, +b: U32,
    +lift_target: {C.at(C.put(board, a, C.Vacant{}), b) == C.at(board, b) : C.Cell},
    source: {C.owns(~C.is_rook, w, C.at(board, a)) == False{} : Bool}, target: {C.target_ok(w, C.at(board, b)) == True{} : Bool},
    +present: {C.owns(~C.is_rook, w, C.at(board, C.castle_rook(a, b))) == True{} : Bool}) ->
    W.Le(W.board(C.special_squares(C.put(C.put(board, a, C.Vacant{}), b, C.Man{w, C.King{}}), w, a, b, True{}, False{})),
         W.board(C.put(C.put(board, a, C.Vacant{}), b, C.Man{w, C.King{}}))):
  +r = C.castle_rook(a, b)
  +lift = C.put(board, a, C.Vacant{})
  +moved = C.put(lift, b, C.Man{w, C.King{}})
  +first = W.distinct_cell(board, U32.to_nat(a), U32.to_nat(r), C.Vacant{},
    e => different(C.owns(~C.is_rook, w), C.at(board, a), C.at(board, r), source, present, e))
  +rook = Equal.trans(Bool, C.owns(~C.is_rook, w, C.at(lift, r)), C.owns(~C.is_rook, w, C.at(board, r)), True{},
    Equal.cong(C.Cell, Bool, C.owns(~C.is_rook, w), C.at(lift, r), C.at(board, r), first), present)
  dest = Equal.trans(Bool, C.owns(~C.is_rook, w, C.at(lift, b)), C.owns(~C.is_rook, w, C.at(board, b)), False{},
    Equal.cong(C.Cell, Bool, C.owns(~C.is_rook, w), C.at(lift, b), C.at(board, b), lift_target), target_no_rook(w, C.at(board, b), target))
  last = W.distinct_cell(lift, U32.to_nat(b), U32.to_nat(r), C.Man{w, C.King{}},
    e => different(C.owns(~C.is_rook, w), C.at(lift, b), C.at(lift, r), dest, rook, e))
  found = Equal.trans(Nat, W.weight(C.at(moved, r)), W.weight(C.at(lift, r)), 1n,
    Equal.cong(C.Cell, Nat, W.weight, C.at(moved, r), C.at(lift, r), last), rook_weight(w, C.at(lift, r), rook))
  rook_shift(moved, U32.to_nat(r), U32.to_nat(((a + b) / 2 : U32)), w, found)

def king_special(+board: C.Board, +rights: U32, +w: Bool, +a: U32, +b: U32, +castle: Bool,
    distance: {U32.is_eq(C.delta(C.file(a), C.file(b)), 2) == castle : Bool},
    path: {K.attacks(a, b) || C.castle(board, rights, w, a, b) == True{} : Bool},
    lift_target: {C.at(C.put(board, a, C.Vacant{}), b) == C.at(board, b) : C.Cell},
    source: {C.owns(~C.is_rook, w, C.at(board, a)) == False{} : Bool}, target: {C.target_ok(w, C.at(board, b)) == True{} : Bool}) ->
    W.Le(W.board(C.special_squares(C.put(C.put(board, a, C.Vacant{}), b, C.Man{w, C.King{}}), w, a, b, castle, False{})),
         W.board(C.put(C.put(board, a, C.Vacant{}), b, C.Man{w, C.King{}}))):
  match castle:
    case False{}: W.refl(W.board(C.put(C.put(board, a, C.Vacant{}), b, C.Man{w, C.King{}})))
    case True{}:
      +has = C.owns(~C.is_rook, w, C.at(board, C.castle_rook(a, b)))
      castle_weight(board, w, a, b, lift_target, source, target, required_rook(board, rights, w, a, b, has, {==}, path, distance))

def payment(+w: Bool, +c: C.Cell, +n: Nat, ok: {C.target_ok(w, c) == True{} : Bool}) ->
    W.Le(charge(Bool.not(C.vacant(c)), n), Nat.add(W.weight(c), n)):
  match c:
    case C.Vacant{}: W.refl(n)
    case C.Man{+color, C.King{}}:
      Empty.absurd(W.Le(1n+n, n), Move.absurd_bool(K.and_right(Bool.xor(color, w), False{}, ok)))
    case C.Man{_, C.Pawn{}}: W.weaken(n, 1n+n, W.weaken(n, n, W.refl(n)))
    case C.Man{_, C.Queen{}}: W.refl(n)
    case C.Man{_, C.Rook{}}: W.refl(n)
    case C.Man{_, C.Bishop{}}: W.refl(n)
    case C.Man{_, C.Knight{}}: W.refl(n)

def regular(+board: C.Board, +w: Bool, +a: U32, +b: U32, +k: C.KindOfMan,
            +target: {C.target_ok(w, C.at(board, b)) == True{} : Bool},
            source: {W.weight(C.at(board, a)) == W.kind(k) : Nat},
            lift_target: {C.at(C.put(board, a, C.Vacant{}), b) == C.at(board, b) : C.Cell}) ->
    W.Le(charge(Bool.not(C.vacant(C.at(board, b))), W.board(C.put(C.put(board, a, C.Vacant{}), b, C.Man{w, k}))), W.board(board)):
  +after = W.board(C.put(C.put(board, a, C.Vacant{}), b, C.Man{w, k}))
  +dst = C.at(board, b)
  W.trans(charge(Bool.not(C.vacant(dst)), after), Nat.add(W.weight(dst), after), W.board(board),
    payment(w, dst, after, target), W.relocate(board, U32.to_nat(a), U32.to_nat(b), C.Man{w, k}, source, lift_target))

def charge_le(+zero: Bool, +a: Nat, +b: Nat, ok: W.Le(a, b)) -> W.Le(charge(zero, a), charge(zero, b)):
  match zero:
    case True{}: ok
    case False{}: ok

def ordinary_board(+board: C.Board, +w: Bool, +k: C.KindOfMan, +a: U32, +b: U32, +z: U32,
                   regular: {z == 0 : U32}, nonking: {C.is_king(k) == False{} : Bool}, nonpawn: {C.is_pawn(k) == False{} : Bool}) ->
    {C.after_piece(board, w, k, a, b, z) == C.put(C.put(board, a, C.Vacant{}), b, C.Man{w, k}) : C.Board}:
  +moved = C.put(C.put(board, a, C.Vacant{}), b, C.Man{w, k})
  %Equal.sym(U32, z, 0, regular) : {C.after_piece(board, w, k, a, b, _) == moved : C.Board}
  %Equal.sym(Bool, C.is_king(k), False{}, nonking) :
    {C.special_squares(moved, w, a, b, _ && U32.is_eq(C.delta(C.file(a), C.file(b)), 2),
      C.is_pawn(k) && U32.is_ne(C.file(a), C.file(b)) && C.vacant(C.at(board, b))) == moved : C.Board}
  %Equal.sym(Bool, C.is_pawn(k), False{}, nonpawn) :
    {C.special_squares(moved, w, a, b, False{}, _ && U32.is_ne(C.file(a), C.file(b)) && C.vacant(C.at(board, b))) == moved : C.Board}
  {==}

def result_step(+board: C.Board, +w: Bool, +rights: U32, +h: Nat, +a: U32, +b: U32, +z: U32, +k: C.KindOfMan,
                nonpawn: {C.is_pawn(k) == False{} : Bool},
                bound: W.Le(charge(Bool.not(C.vacant(C.at(board, b))), W.board(C.after_piece(board, w, k, a, b, z))), W.board(board))) ->
    Step(h, W.board(board), C.result(board, w, rights, h, a, b, z, k)):
  +after = W.board(C.after_piece(board, w, k, a, b, z))
  +hit = Bool.not(C.vacant(C.at(board, b)))
  (W.lower(charge(hit, after), charge(C.is_pawn(k) || hit, after), W.board(board),
    Equal.cong(Bool, Nat, p => charge(p || hit, after), False{}, C.is_pawn(k), Equal.sym(Bool, C.is_pawn(k), False{}, nonpawn)), bound), {==})

def normal_step(+board: C.Board, +w: Bool, +rights: U32, +h: Nat, +a: U32, +b: U32, +z: U32, +k: C.KindOfMan,
                nonking: {C.is_king(k) == False{} : Bool}, +nonpawn: {C.is_pawn(k) == False{} : Bool},
                zero: {U32.is_eq(z, 0) == True{} : Bool}, target: {C.target_ok(w, C.at(board, b)) == True{} : Bool},
                source: {W.weight(C.at(board, a)) == W.kind(k) : Nat},
                keep: {C.at(C.put(board, a, C.Vacant{}), b) == C.at(board, b) : C.Cell}) ->
    Step(h, W.board(board), C.result(board, w, rights, h, a, b, z, k)):
  +base = C.put(C.put(board, a, C.Vacant{}), b, C.Man{w, k})
  +after = C.after_piece(board, w, k, a, b, z)
  +hit = Bool.not(C.vacant(C.at(board, b)))
  same = ordinary_board(board, w, k, a, b, z, Move.eq_u32(z, 0, zero), nonking, nonpawn)
  result_step(board, w, rights, h, a, b, z, k, nonpawn, W.lower(charge(hit, W.board(base)), charge(hit, W.board(after)), W.board(board),
    Equal.cong(C.Board, Nat, t => charge(hit, W.board(t)), base, after, Equal.sym(C.Board, after, base, same)),
    regular(board, w, a, b, k, target, source, keep)))

def king_weight(+board: C.Board, +w: Bool, +rights: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +z: U32,
                +color: Bool, +at_source: {C.at(board, a) == C.Man{color, C.King{}} : C.Cell},
                +target: {C.target_ok(w, C.at(board, b)) == True{} : Bool},
                geom: {C.geometry(board, rights, w, ep, a, b, z, C.King{}) == True{} : Bool},
                +keep: {C.at(C.put(board, a, C.Vacant{}), b) == C.at(board, b) : C.Cell}) ->
    Step(h, W.board(board), C.result(board, w, rights, h, a, b, z, C.King{})):
  +src = C.at(board, a)
  +king = {C.Man{color, C.King{}} : C.Cell}
  +base = C.put(C.put(board, a, C.Vacant{}), b, C.Man{w, C.King{}})
  +after = C.after_piece(board, w, C.King{}, a, b, 0)
  +hit = Bool.not(C.vacant(C.at(board, b)))
  no_rook = Equal.trans(Bool, C.owns(~C.is_rook, w, src), C.owns(~C.is_rook, w, king), False{},
    Equal.cong(C.Cell, Bool, C.owns(~C.is_rook, w), src, king, at_source), Move.and_false(Bool.not(Bool.xor(color, w))))
  Move.king_geometry(Step(h, W.board(board), C.result(board, w, rights, h, a, b, z, C.King{})), board, rights, w, ep, a, b, z, geom,
    zero => path =>
      bound = king_special(board, rights, w, a, b, U32.is_eq(C.delta(C.file(a), C.file(b)), 2), {==}, path, keep, no_rook, target)
      moved = regular(board, w, a, b, C.King{}, target, Equal.cong(C.Cell, Nat, W.weight, src, king, at_source), keep)
      %Equal.sym(U32, z, 0, Move.eq_u32(z, 0, zero)) : Step(h, W.board(board), C.result(board, w, rights, h, a, b, _, C.King{}))
      (W.trans(charge(hit, W.board(after)), charge(hit, W.board(base)), W.board(board), charge_le(hit, W.board(after), W.board(base), bound), moved), {==}))

def nonpawn_step(+board: C.Board, +w: Bool, +rights: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +z: U32, +color: Bool, +k: C.KindOfMan,
               +source: {C.at(board, a) == C.Man{color, k} : C.Cell}, no: {C.is_pawn(k) == False{} : Bool},
               +target: {C.target_ok(w, C.at(board, b)) == True{} : Bool},
               geom: {C.geometry(board, rights, w, ep, a, b, z, k) == True{} : Bool},
               keep: {C.at(C.put(board, a, C.Vacant{}), b) == C.at(board, b) : C.Cell}) ->
    Step(h, W.board(board), C.result(board, w, rights, h, a, b, z, k)):
  match k:
    case C.King{}: king_weight(board, w, rights, ep, h, a, b, z, color, source, target, geom, keep)
    case C.Pawn{}: Empty.absurd(Step(h, W.board(board), C.result(board, w, rights, h, a, b, z, C.Pawn{})), Move.absurd_bool(Equal.sym(Bool, True{}, False{}, no)))
    case C.Queen{}:
      normal_step(board, w, rights, h, a, b, z, C.Queen{}, {==}, {==},
        K.and_left(U32.is_eq(z, 0), C.attacks_from(board, w, C.Queen{}, a, b), geom), target,
        Equal.cong(C.Cell, Nat, W.weight, C.at(board, a), C.Man{color, C.Queen{}}, source), keep)
    case C.Rook{}:
      normal_step(board, w, rights, h, a, b, z, C.Rook{}, {==}, {==},
        K.and_left(U32.is_eq(z, 0), C.attacks_from(board, w, C.Rook{}, a, b), geom), target,
        Equal.cong(C.Cell, Nat, W.weight, C.at(board, a), C.Man{color, C.Rook{}}, source), keep)
    case C.Bishop{}:
      normal_step(board, w, rights, h, a, b, z, C.Bishop{}, {==}, {==},
        K.and_left(U32.is_eq(z, 0), C.attacks_from(board, w, C.Bishop{}, a, b), geom), target,
        Equal.cong(C.Cell, Nat, W.weight, C.at(board, a), C.Man{color, C.Bishop{}}, source), keep)
    case C.Knight{}:
      normal_step(board, w, rights, h, a, b, z, C.Knight{}, {==}, {==},
        K.and_left(U32.is_eq(z, 0), C.attacks_from(board, w, C.Knight{}, a, b), geom), target,
        Equal.cong(C.Cell, Nat, W.weight, C.at(board, a), C.Man{color, C.Knight{}}, source), keep)

def excludes_pawn(+k: C.KindOfMan, +c: C.Cell, +color: Bool, found: {c == C.Man{color, k} : C.Cell}, room: W.Le(W.weight(c), 2n)) -> {C.is_pawn(k) == False{} : Bool}:
  match k:
    case C.Pawn{}:
      bad = W.lower(W.weight(c), 3n, 2n, Equal.cong(C.Cell, Nat, W.weight, c, C.Man{color, C.Pawn{}}, found), room)
      Empty.absurd({True{} == False{} : Bool}, bad)
    case C.King{}: {==}
    case C.Queen{}: {==}
    case C.Rook{}: {==}
    case C.Bishop{}: {==}
    case C.Knight{}: {==}

def chess_step(+board: C.Board, +w: Bool, +rights: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +z: U32, +color: Bool, +k: C.KindOfMan,
               +source: {C.at(board, a) == C.Man{color, k} : C.Cell}, room: W.Le(W.board(board), 2n),
               +target: {C.target_ok(w, C.at(board, b)) == True{} : Bool},
               geom: {C.geometry(board, rights, w, ep, a, b, z, k) == True{} : Bool},
               keep: {C.at(C.put(board, a, C.Vacant{}), b) == C.at(board, b) : C.Cell}) ->
    Step(h, W.board(board), C.result(board, w, rights, h, a, b, z, k)):
  +src = C.at(board, a)
  no = excludes_pawn(k, src, color, source, W.trans(W.weight(src), W.board(board), 2n, W.lost(board, U32.to_nat(a)), room))
  nonpawn_step(board, w, rights, ep, h, a, b, z, color, k, source, no, target, geom, keep)

def All(+h: Nat, +limit: Nat, xs: E.Rows) -> Data:
  match xs:
    case Nil{}: Unit
    case r <> t: Sigma<&2, &2, Step(h, limit, r), _ => All(h, limit, t)>

def candidate(+board: C.Board, +w: Bool, +rights: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +z: U32,
              +c: C.Cell, +source: {C.at(board, a) == c : C.Cell}, room: W.Le(W.board(board), 2n)) ->
    All(h, W.board(board), C.candidate(board, w, rights, ep, h, a, b, z, c)):
  match c:
    case C.Vacant{}: Unit{}
    case C.Man{+color, +k}:
      Move.occupied(xs => All(h, W.board(board), xs), board, w, rights, ep, h, a, b, z, color, k, Unit{},
        turn => +target => geom => safe =>
          +src = C.at(board, a)
          home = Equal.trans(Bool, C.target_ok(w, src), C.target_ok(w, C.Man{color, k}), False{},
            Equal.cong(C.Cell, Bool, C.target_ok(w), src, C.Man{color, k}, source), home_target(w, color, k, turn))
          keep = W.distinct_cell(board, U32.to_nat(a), U32.to_nat(b), C.Vacant{},
            e => different(C.target_ok(w), src, C.at(board, b), home, target, e))
          (chess_step(board, w, rights, ep, h, a, b, z, color, k, source, room, target, geom, keep), Unit{}))

def on_board(+ok: Bool, +board: C.Board, +w: Bool, +rights: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +z: U32,
             room: W.Le(W.board(board), 2n)) -> All(h, W.board(board), C.on_board(ok, board, w, rights, ep, h, a, b, z)):
  match ok:
    case False{}: Unit{}
    case True{}: candidate(board, w, rights, ep, h, a, b, z, C.at(board, a), {==}, room)

def reference(+p: C.Position, +a: U32, +b: U32, +z: U32, room: W.Le(W.pieces(p), 2n)) ->
    All(C.clock(p), W.pieces(p), C.reference(p, C.Step{a, b, z})):
  match p:
    case C.Pos{+board, +w, +r, +ep, +h}: on_board(U32.is_lt(a, 64) && U32.is_lt(b, 64), board, w, r, ep, h, a, b, z, room)

def append(+h: Nat, +limit: Nat, +xs: E.Rows, +ys: E.Rows, a: All(h, limit, xs), b: All(h, limit, ys)) -> All(h, limit, E.append(xs, ys)):
  match xs:
    case Nil{}: b
    case r <> +tail:
      (first, others) = a
      (first, append(h, limit, tail, ys, others, b))

def promotion_steps(+p: C.Position, +a: U32, +b: U32, +n: Nat, +domain: W.Le(W.pieces(p), 2n)) -> All(C.clock(p), W.pieces(p), E.promotions(p, a, b, n)):
  match n:
    case 0n: Unit{}
    case 1n++i:
      +z = U32.from_nat(i)
      append(C.clock(p), W.pieces(p), C.reference(p, C.Step{a, b, z}), E.promotions(p, a, b, i),
        reference(p, a, b, z, domain), promotion_steps(p, a, b, i, domain))

def destination_steps(+p: C.Position, +a: U32, +n: Nat, +domain: W.Le(W.pieces(p), 2n)) -> All(C.clock(p), W.pieces(p), E.destinations(p, a, n)):
  match n:
    case 0n: Unit{}
    case 1n++i:
      +b = U32.from_nat(i)
      append(C.clock(p), W.pieces(p), E.promotions(p, a, b, 5n), E.destinations(p, a, i),
        promotion_steps(p, a, b, 5n, domain), destination_steps(p, a, i, domain))

def source_steps(+p: C.Position, +n: Nat, +domain: W.Le(W.pieces(p), 2n)) -> All(C.clock(p), W.pieces(p), E.sources(p, n)):
  match n:
    case 0n: Unit{}
    case 1n++i:
      +a = U32.from_nat(i)
      append(C.clock(p), W.pieces(p), E.destinations(p, a, 64n), E.sources(p, i),
        destination_steps(p, a, 64n, domain), source_steps(p, i, domain))

def steps(+p: C.Position, +n: Nat, domain: W.Le(W.pieces(p), 2n)) -> All(C.clock(p), W.pieces(p), E.moves_to(p, n)):
  match p:
    case C.Pos{+board, +w, +rights, +ep, +h}: source_steps(C.Pos{board, w, rights, ep, h}, n, domain)

def legal(+p: C.Position, room: W.Le(W.pieces(p), 2n)) -> All(C.clock(p), W.pieces(p), Fast.moves(p, 64n)):
  %Equal.sym(E.Rows, Fast.moves(p, 64n), E.moves_to(p, 64n), Fast.exact(p, 64n)) : All(C.clock(p), W.pieces(p), _)
  steps(p, 64n, room)
