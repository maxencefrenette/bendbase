import Base
import ../laws/move_rules.bend as C
import ../laws/laws.bend as L
import ./three_man_material.bend as Q
import ./kvk_move.bend as M
import ./king_safety.bend as K
import ./move_exact.bend as E

def active(p: C.Position) -> Bool:
  match p:
    case C.Pos{board, _, _, _, _}: Q.has_extra(board)

def Step(+h: Nat, +r: C.MoveResult) -> Data:
  Either<&2, &2, {C.clock(L.child(r)) == 1n+h : Nat}, M.Invariant(L.child(r))>

def All(+h: Nat, xs: E.Rows) -> Data:
  match xs:
    case Nil{}: Unit
    case +r <> tail: Sigma<&2, &2, Step(h, r), _ => All(h, tail)>

def append_all(+h: Nat, +xs: E.Rows, +ys: E.Rows, left: All(h, xs), right: All(h, ys)) -> All(h, E.append(xs, ys)):
  match xs:
    case Nil{}: right
    case head <> +tail:
      (first, rest) = left
      (first, append_all(h, tail, ys, rest, right))

def king_target(+owner: Bool, +w: Bool, +c: C.Cell, pieces: Q.allowed(owner, c),
                  target: {C.target_ok(w, c) == True{} : Bool}) ->
    {C.vacant(c) == True{} : Bool} | {Q.extra(c) == True{} : Bool}:
  match c:
    case C.Vacant{}: Inl{{==}}
    case C.Man{_, C.Queen{}}: Inr{{==}}
    case C.Man{_, C.Bishop{}}: Inr{{==}}
    case C.Man{_, C.Knight{}}: Inr{{==}}
    case C.Man{+color, C.King{}}:
      bad = K.and_right(Bool.xor(color, w), False{}, target)
      Empty.absurd({C.vacant(c) == True{} : Bool} | {Q.extra(c) == True{} : Bool}, M.absurd_bool(bad))
    case C.Man{_, C.Pawn{}}: Empty.absurd({C.vacant(c) == True{} : Bool} | {Q.extra(c) == True{} : Bool}, pieces)
    case C.Man{_, C.Rook{}}: Empty.absurd({C.vacant(c) == True{} : Bool} | {Q.extra(c) == True{} : Bool}, pieces)

def quiet_target(+h: Nat, +c: C.Cell, empty: {C.vacant(c) == True{} : Bool}) ->
    {C.next_clock(h, Bool.not(C.vacant(c))) == 1n+h : Nat}:
  %Equal.sym(Bool, C.vacant(c), True{}, empty) : {C.next_clock(h, Bool.not(_)) == 1n+h : Nat}
  {==}

def king_step(+board: C.Board, +w: Bool, +rights: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +z: U32,
              +owner: Bool, +pieces: Q.OneExtra(board, owner),
              geom: {C.geometry(board, rights, w, ep, a, b, z, C.King{}) == True{} : Bool},
              safe: {C.king_safe(64n, C.after_piece(board, w, C.King{}, a, b, z), w) == True{} : Bool},
              victim: {C.vacant(C.at(board, b)) == True{} : Bool} | {Q.extra(C.at(board, b)) == True{} : Bool}) ->
    Step(h, C.result(board, w, rights, h, a, b, z, C.King{})):
  match victim:
    case Inl{empty}: Inl{quiet_target(h, C.at(board, b), empty)}
    case Inr{found}:
      +r = C.castle_rook(a, b)
      no_rook = Q.rook_absent(owner, w, C.at(board, r), Q.lookup(board, U32.to_nat(r), owner, pieces))
      no_castle = M.castle_without_rook(board, rights, w, a, b, no_rook)
      M.king_geometry(Step(h, C.result(board, w, rights, h, a, b, z, C.King{})), board, rights, w, ep, a, b, z, geom,
        zero => path =>
          step = M.only_step(K.attacks(a, b), C.castle(board, rights, w, a, b), path, no_castle)
          ordinary = M.step_file(C.delta(C.file(a), C.file(b)), C.delta(C.rank(a), C.rank(b)), step)
          bare = Q.capture_bare(board, w, a, b, z, owner, pieces, found, M.eq_u32(z, 0, zero), ordinary)
          Inr{(bare, M.next_safe(C.after_piece(board, w, C.King{}, a, b, z), w, safe))})

def turn_color(+w: Bool, +color: Bool, turn: {Bool.not(Bool.xor(w, color)) == True{} : Bool}) -> {w == color : Bool}:
  match w color:
    case True{} True{}: {==}
    case False{} False{}: {==}
    case False{} True{}: turn
    case True{} False{}: Equal.sym(Bool, False{}, True{}, turn)

def xor_self(+w: Bool) -> {Bool.xor(w, w) == False{} : Bool}:
  match w:
    case True{}: {==}
    case False{}: {==}

def extra_target(+w: Bool, +c: C.Cell, allowed: Q.allowed(w, c), target: {C.target_ok(w, c) == True{} : Bool}) ->
    {C.vacant(c) == True{} : Bool}:
  match c:
    case C.Vacant{}: {==}
    case C.Man{+color, C.King{}}: K.and_right(Bool.xor(color, w), False{}, target)
    case C.Man{+color, C.Queen{}}:
      same = K.and_left(Bool.xor(color, w), True{}, target)
      %xor_self(w) : {_ == True{} : Bool}
      %allowed : {Bool.xor(_, w) == True{} : Bool}
      same
    case C.Man{+color, C.Bishop{}}:
      same = K.and_left(Bool.xor(color, w), True{}, target)
      %xor_self(w) : {_ == True{} : Bool}
      %allowed : {Bool.xor(_, w) == True{} : Bool}
      same
    case C.Man{+color, C.Knight{}}:
      same = K.and_left(Bool.xor(color, w), True{}, target)
      %xor_self(w) : {_ == True{} : Bool}
      %allowed : {Bool.xor(_, w) == True{} : Bool}
      same
    case C.Man{_, C.Pawn{}}: Empty.absurd({False{} == True{} : Bool}, allowed)
    case C.Man{_, C.Rook{}}: Empty.absurd({False{} == True{} : Bool}, allowed)

def change_owner(+a: Bool, +b: Bool, +c: C.Cell, e: {a == b : Bool}, allowed: Q.allowed(a, c)) -> Q.allowed(b, c):
  %e : Q.allowed(_, c)
  allowed

def extra_empty(+owner: Bool, +w: Bool, +c: C.Cell, e: {owner == w : Bool}, allowed: Q.allowed(owner, c),
                target: {C.target_ok(w, c) == True{} : Bool}) -> {C.vacant(c) == True{} : Bool}:
  extra_target(w, c, change_owner(owner, w, c, e, allowed), target)

def nonpawn_clock(+h: Nat, +vacant: Bool, +pawn: Bool, ordinary: {pawn == False{} : Bool},
                  quiet: {C.next_clock(h, Bool.not(vacant)) == 1n+h : Nat}) ->
    {C.next_clock(h, pawn || Bool.not(vacant)) == 1n+h : Nat}:
  %Equal.sym(Bool, pawn, False{}, ordinary) : {C.next_clock(h, _ || Bool.not(vacant)) == 1n+h : Nat}
  quiet

def extra_moves(+k: C.KindOfMan, +board: C.Board, +w: Bool, +rights: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +z: U32,
                +owner: Bool, +color: Bool, pieces: Q.OneExtra(board, owner), source: {color == owner : Bool},
                ordinary: {C.is_pawn(k) == False{} : Bool}) ->
    All(h, C.candidate(board, w, rights, ep, h, a, b, z, C.Man{color, k})):
  M.occupied(xs => All(h, xs), board, w, rights, ep, h, a, b, z, color, k, Unit{},
    turn => target => _ => _ =>
      same = Equal.trans(Bool, w, color, owner, turn_color(w, color, turn), source)
      empty = extra_empty(owner, w, C.at(board, b), Equal.sym(Bool, w, owner, same),
                Q.lookup(board, U32.to_nat(b), owner, pieces), target)
      clock = quiet_target(h, C.at(board, b), empty)
      (Inl{nonpawn_clock(h, C.vacant(C.at(board, b)), C.is_pawn(k), ordinary, clock)}, Unit{}))

def candidate_steps(+board: C.Board, +w: Bool, +rights: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +z: U32,
                    +owner: Bool, +pieces: Q.OneExtra(board, owner), +c: C.Cell, source: Q.allowed(owner, c)) ->
    All(h, C.candidate(board, w, rights, ep, h, a, b, z, c)):
  match c:
    case C.Vacant{}: Unit{}
    case C.Man{+color, C.King{}}:
      M.occupied(xs => All(h, xs), board, w, rights, ep, h, a, b, z, color, C.King{}, Unit{},
        _ => target => geom => safe => (king_step(board, w, rights, ep, h, a, b, z, owner, pieces, geom, safe,
          king_target(owner, w, C.at(board, b), Q.lookup(board, U32.to_nat(b), owner, pieces), target)), Unit{}))
    case C.Man{+color, C.Queen{}}:
      extra_moves(C.Queen{}, board, w, rights, ep, h, a, b, z, owner, color, pieces, source, {==})
    case C.Man{+color, C.Bishop{}}:
      extra_moves(C.Bishop{}, board, w, rights, ep, h, a, b, z, owner, color, pieces, source, {==})
    case C.Man{+color, C.Knight{}}:
      extra_moves(C.Knight{}, board, w, rights, ep, h, a, b, z, owner, color, pieces, source, {==})
    case C.Man{_, C.Pawn{}}: Empty.absurd(All(h, C.candidate(board, w, rights, ep, h, a, b, z, c)), source)
    case C.Man{_, C.Rook{}}: Empty.absurd(All(h, C.candidate(board, w, rights, ep, h, a, b, z, c)), source)

def board_steps(+ok: Bool, +board: C.Board, +w: Bool, +rights: U32, +ep: U32, +h: Nat, +a: U32, +b: U32, +z: U32,
                +owner: Bool, +pieces: Q.OneExtra(board, owner)) -> All(h, C.on_board(ok, board, w, rights, ep, h, a, b, z)):
  match ok:
    case False{}: Unit{}
    case True{}: candidate_steps(board, w, rights, ep, h, a, b, z, owner, pieces, C.at(board, a), Q.lookup(board, U32.to_nat(a), owner, pieces))

def Domain(p: C.Position) -> Data:
  match p:
    case C.Pos{board, _, _, _, _}: Q.Sides(board)

def reference_steps(+p: C.Position, +a: U32, +b: U32, +z: U32, domain: Domain(p)) ->
    All(C.clock(p), C.reference(p, C.Step{a, b, z})):
  match p:
    case C.Pos{+board, +w, +rights, +ep, +h}:
      (owner, pieces) = domain
      board_steps(U32.is_lt(a, 64) && U32.is_lt(b, 64), board, w, rights, ep, h, a, b, z, owner, pieces)

def promotion_steps(+p: C.Position, +a: U32, +b: U32, +n: Nat, +domain: Domain(p)) -> All(C.clock(p), E.promotions(p, a, b, n)):
  match n:
    case 0n: Unit{}
    case 1n++i:
      +z = U32.from_nat(i)
      append_all(C.clock(p), C.reference(p, C.Step{a, b, z}), E.promotions(p, a, b, i),
        reference_steps(p, a, b, z, domain), promotion_steps(p, a, b, i, domain))

def destination_steps(+p: C.Position, +a: U32, +n: Nat, +domain: Domain(p)) -> All(C.clock(p), E.destinations(p, a, n)):
  match n:
    case 0n: Unit{}
    case 1n++i:
      +b = U32.from_nat(i)
      append_all(C.clock(p), E.promotions(p, a, b, 5n), E.destinations(p, a, i),
        promotion_steps(p, a, b, 5n, domain), destination_steps(p, a, i, domain))

def source_steps(+p: C.Position, +n: Nat, +domain: Domain(p)) -> All(C.clock(p), E.sources(p, n)):
  match n:
    case 0n: Unit{}
    case 1n++i:
      +a = U32.from_nat(i)
      append_all(C.clock(p), E.destinations(p, a, 64n), E.sources(p, i),
        destination_steps(p, a, 64n, domain), source_steps(p, i, domain))

def steps(+p: C.Position, +n: Nat, domain: Domain(p)) -> All(C.clock(p), E.moves_to(p, n)):
  match p:
    case C.Pos{+board, +w, +rights, +ep, +h}: source_steps(C.Pos{board, w, rights, ep, h}, n, domain)
