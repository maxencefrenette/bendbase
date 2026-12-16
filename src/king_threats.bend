import Base
import ../laws/move_rules.bend as C
import ./sparse_board.bend as B
import ./sparse_safety.bend as Safe
import ./board_attacks.bend as Lines
import ./board_symmetry.bend as Colors
import ./occupied_squares.bend as S
import ./fixed_move.bend as H
import ./fixed_safety.bend as Check
import ./fixed_board.bend as Fixed
import ./unpinned.bend as Pin
import ./kvk_move.bend as Move
import ./king_safety.bend as K

# Collect the opponents once when lifting a king. Ignore intervening
# blockers here. A square missed by all these attacks is safe, and a
# possible attack still gets the full legality check after landing.
type Threat is Data:
  NoneSeen{}
  One{a: U32, k: C.KindOfMan}
  Two{a: U32, k: C.KindOfMan, b: U32, l: C.KindOfMan}
  Three{a: U32, k: C.KindOfMan, b: U32, l: C.KindOfMan, c: U32, m: C.KindOfMan}
  Unknown{}

def push(acc: Threat, s: U32, k: C.KindOfMan) -> Threat:
  match acc:
    case NoneSeen{}: One{s, k}
    case One{a, l}: Two{a, l, s, k}
    case Two{a, l, b, m}: Three{a, l, b, m, s, k}
    case _: Unknown{}

# A second friendly king would need its own safety check. Keep that
# case on the general path even for malformed source boards.
def friendly(king: Bool, acc: Threat) -> Threat:
  match king:
    case True{}: Unknown{}
    case False{}: acc

def insert(acc: Threat, on: Bool, s: U32, +k: C.KindOfMan) -> Threat:
  match on:
    case False{}: friendly(C.is_king(k), acc)
    case True{}: push(acc, s, k)

def include(~T: Data, ~next: Bool -> T -> Nat -> U32 -> Threat -> Threat,
    +who: Bool, t: Fixed.Slot<T>, n: Nat, +a: U32, acc: Threat) -> Threat:
  match t n:
    case Fixed.Empty{_} _: acc
    case Fixed.Held{_, _, _, _} 0n: acc
    case Fixed.Held{_, v, k, tail} 1n+j:
      next(who, tail, j, U32.inc(a), insert(acc, Bool.not(Bool.xor(v, who)), a, k))

def scan(~T: Data, ~next: Bool -> T -> Nat -> U32 -> Threat -> Threat,
    who: Bool, +t: Fixed.Slot<T>, +n: Nat, a: U32, acc: Threat) -> Threat:
  +d = Fixed.gap(~T, t)
  include(~T, ~next, who, t, Nat.sub(n, d), S.offset(Nat.min(n, d), a), acc)

def end(who: Bool, t: Nat, n: Nat, a: U32, acc: Threat) -> Threat: acc

def last(who: Bool, t: Fixed.Slot<Nat>, n: Nat, a: U32, acc: Threat) -> Threat:
  scan(~Nat, ~end, who, t, n, a, acc)

def pair(who: Bool, t: Fixed.Slot<Fixed.Slot<Nat>>, n: Nat, a: U32, acc: Threat) -> Threat:
  scan(~Fixed.Slot<Nat>, ~last, who, t, n, a, acc)

def prepare(t: H.Cleared, w: Bool, k: C.KindOfMan) -> Threat:
  match t k:
    case H.Slots{s} C.King{}: scan(~Fixed.Slot<Fixed.Slot<Nat>>, ~pair, Bool.not(w), s, 64n, 0, NoneSeen{})
    case _ _: Unknown{}

# Test the attack pattern before looking for blockers. All sliding
# pieces with no alignment can be dismissed without walking a ray.
def reaches(w: Bool, k: C.KindOfMan, +a: U32, +b: U32) -> Bool:
  match k:
    case C.King{}: U32.is_eq(U32.max(C.delta(C.file(a),C.file(b)),C.delta(C.rank(a),C.rank(b))),1)
    case C.Knight{}: U32.is_eq(U32.mul(C.delta(C.file(a),C.file(b)),C.delta(C.rank(a),C.rank(b))),2)
    case C.Pawn{}: U32.is_eq(C.delta(C.file(a),C.file(b)),1) && C.advance(w,a,b,1)
    case C.Bishop{}: Lines.diagonal(a,b)
    case C.Rook{}: Lines.straight(a,b)
    case C.Queen{}: Lines.queen_line(a,b)

def danger(threat: Threat, +v: Bool, +d: U32) -> Bool:
  match threat:
    case NoneSeen{}: False{}
    case One{a, k}: reaches(v, k, a, d)
    case Two{a, k, b, l}: reaches(v, k, a, d) || reaches(v, l, b, d)
    case Three{a, k, b, l, c, m}: reaches(v, k, a, d) || reaches(v, l, b, d) || reaches(v, m, c, d)
    case Unknown{}: True{}

def clear(threat: Threat, w: Bool, b: U32) -> Bool: Bool.not(danger(threat, Bool.not(w), b))

def miss(+on: Bool, +board: C.Board, +a: U32, +b: U32, no: {on == False{} : Bool}) ->
    {Lines.line(on, board, a, b) == False{} : Bool}:
  match on:
    case False{}: {==}
    case True{}: Empty.absurd({Lines.line(True{}, board, a, b) == False{} : Bool}, Move.absurd_bool(Equal.sym(Bool, True{}, False{}, no)))

def missed(+t: C.Board, +w: Bool, +k: C.KindOfMan, +a: U32, +b: U32,
    no: {reaches(w, k, a, b) == False{} : Bool}) ->
    {Lines.attacks(t, w, k, a, b) == False{} : Bool}:
  match k:
    case C.Bishop{}: miss(Lines.diagonal(a, b), t, a, b, no)
    case C.Rook{}: miss(Lines.straight(a, b), t, a, b, no)
    case C.Queen{}: miss(Lines.queen_line(a, b), t, a, b, no)
    case C.Pawn{}: no
    case C.Knight{}: no
    case C.King{}: no

def pushed(+acc: Threat, +s: U32, +k: C.KindOfMan, +who: Bool, +d: U32,
    no: {danger(push(acc, s, k), who, d) == False{} : Bool}) ->
    {danger(acc, who, d) || reaches(who, k, s, d) == False{} : Bool}:
  match acc:
    case NoneSeen{}: no
    case One{_, _}: no
    case Two{_, _, _, _}: no
    case Three{_, _, _, _, _, _}:
      Empty.absurd({danger(acc, who, d) || reaches(who, k, s, d) == False{} : Bool},
        Move.absurd_bool(Equal.sym(Bool, True{}, False{}, no)))
    case Unknown{}: no

def absent(+king: Bool, +acc: Threat, +who: Bool, +d: U32,
    no: {danger(friendly(king, acc), who, d) == False{} : Bool}) -> {king == False{} : Bool}:
  match king:
    case True{}: no
    case False{}: {==}

def previous(+acc: Threat, +on: Bool, +s: U32, +k: C.KindOfMan, +who: Bool, +d: U32,
    +no: {danger(insert(acc, on, s, k), who, d) == False{} : Bool}) -> {danger(acc, who, d) == False{} : Bool}:
  match on:
    case False{}:
      %absent(C.is_king(k), acc, who, d, no) : {danger(friendly(_, acc), who, d) == False{} : Bool}
      no
    case True{}: K.or_left(danger(acc, who, d), reaches(who, k, s, d), pushed(acc, s, k, who, d, no))

def Valid(acc: Threat, xs: S.Men, t: C.Board, +who: Bool, +d: U32) -> Type:
  {danger(acc, who, d) == False{} : Bool} -> {Safe.attacked(xs, t, who, d) == False{} : Bool}

def inserted(+acc: Threat, +xs: S.Men, +t: C.Board, +who: Bool, +d: U32, +v: Bool, +s: U32, +k: C.KindOfMan,
    +on: Bool, valid: Valid(acc, xs, t, who, d), eq: {Colors.same(v, who) == on : Bool},
    no: {danger(insert(acc, on, s, k), who, d) == False{} : Bool}) ->
    {Safe.threatens(on, t, v, k, s, d) || Safe.attacked(xs, t, who, d) == False{} : Bool}:
  match on:
    case False{}: valid(previous(acc, False{}, s, k, who, d, no))
    case True{}:
      +old = danger(acc, who, d)
      +check = reaches(who, k, s, d)
      +neither = pushed(acc, s, k, who, d, no)
      +head = missed(t, who, k, s, d, K.or_right(old, check, neither))
      %Equal.sym(Bool, v, who, Colors.agree(v, who, eq)) :
        {Lines.attacks(t, _, k, s, d) || Safe.attacked(xs, t, who, d) == False{} : Bool}
      %Equal.sym(Bool, Lines.attacks(t, who, k, s, d), False{}, head) :
        {_ || Safe.attacked(xs, t, who, d) == False{} : Bool}
      valid(K.or_left(old, check, neither))

def gather(+w: Bool, t: B.Board, n: Nat, +s: U32, acc: Threat) -> Threat:
  match t n:
    case B.End{_} _: acc
    case B.Occupied{_, _, _, _} 0n: acc
    case B.Occupied{_, v, k, +r} 1n++j:
      +d = B.gap(r)
      gather(w, r, Nat.sub(j, d), S.offset(Nat.min(j, d), U32.inc(s)), insert(acc, Colors.same(v, w), s, k))

def gathered(+w: Bool, +t: B.Board, +n: Nat, +s: U32, +acc: Threat, +xs: S.Men,
    +board: C.Board, +d: U32, valid: Valid(acc, xs, board, w, d)) ->
    Valid(gather(w, t, n, s, acc), B.collect(t, n, s, xs), board, w, d):
  match t n:
    case B.End{_} _: valid
    case B.Occupied{_, _, _, _} 0n: valid
    case B.Occupied{_, +v, +k, +r} 1n++j:
      +gap = B.gap(r)
      +on = Colors.same(v, w)
      gathered(w, r, Nat.sub(j, gap), S.offset(Nat.min(j, gap), U32.inc(s)), insert(acc, on, s, k),
        S.Man{s, v, k} <> xs, board, d, inserted(acc, xs, board, w, d, v, s, k, on, valid, {==}))

def read(w: Bool, +t: B.Board, +n: Nat, s: U32, acc: Threat) -> Threat:
  +d = B.gap(t)
  gather(w, t, Nat.sub(n, d), S.offset(Nat.min(n, d), s), acc)

def included(~T: Data, ~tail: T -> B.Board, ~next: Bool -> T -> Nat -> U32 -> Threat -> Threat,
    +who: Bool, +t: Fixed.Slot<T>, +n: Nat, +a: U32, +acc: Threat,
    more: @+u:T -> @+j:Nat -> @+b:U32 -> @+z:Threat -> {next(who, u, j, b, z) == read(who, tail(u), j, b, z) : Threat}) ->
    {include(~T, ~next, who, t, n, a, acc) == gather(who, Fixed.node(~T, ~tail, t), n, a, acc) : Threat}:
  match t n:
    case Fixed.Empty{_} _: {==}
    case Fixed.Held{_, _, _, _} 0n: {==}
    case Fixed.Held{_, +v, +k, +r} 1n++j:
      more(r, j, U32.inc(a), insert(acc, Colors.same(v, who), a, k))

def scanned(~T: Data, ~tail: T -> B.Board, ~next: Bool -> T -> Nat -> U32 -> Threat -> Threat,
    +who: Bool, +t: Fixed.Slot<T>, +n: Nat, +a: U32, +acc: Threat,
    more: @+u:T -> @+j:Nat -> @+b:U32 -> @+z:Threat -> {next(who, u, j, b, z) == read(who, tail(u), j, b, z) : Threat}) ->
    {scan(~T, ~next, who, t, n, a, acc) == read(who, Fixed.node(~T, ~tail, t), n, a, acc) : Threat}:
  +d = Fixed.gap(~T, t)
  +b = Fixed.node(~T, ~tail, t)
  %Fixed.same_gap(~T, ~tail, t) :
    {scan(~T, ~next, who, t, n, a, acc) == gather(who, b, Nat.sub(n, _), S.offset(Nat.min(n, _), a), acc) : Threat}
  included(~T, ~tail, ~next, who, t, Nat.sub(n, d), S.offset(Nat.min(n, d), a), acc, more)

def prepared(+s: Fixed.Three, +w: Bool) ->
    {prepare(H.Slots{s}, w, C.King{}) == read(Bool.not(w), Fixed.as3(s), 64n, 0, NoneSeen{}) : Threat}:
  +who = Bool.not(w)
  scanned(~Fixed.Slot<Fixed.Slot<Nat>>, ~Fixed.as2, ~pair, who, s, 64n, 0, NoneSeen{},
    +t => +n => +a => +x => scanned(~Fixed.Slot<Nat>, ~Fixed.as1, ~last, who, t, n, a, x,
      +r => +j => +b => +y => scanned(~Nat, ~Fixed.as0, ~end, who, r, j, b, y, +u => +v => +c => +z => {==})))

def safe(+t: B.Board, +who: Bool, +b: U32, yes: {Bool.not(danger(read(who, t, 64n, 0, NoneSeen{}), who, b)) == True{} : Bool}) ->
    {Bool.not(C.attacked(B.expand(t), 64n, who, b)) == True{} : Bool}:
  +board = B.expand(t)
  +d = B.gap(t)
  +no = K.not_true(danger(read(who, t, 64n, 0, NoneSeen{}), who, b), yes)
  +miss = gathered(who, t, Nat.sub(64n, d), S.offset(Nat.min(64n, d), 0), NoneSeen{}, [], board, b, _ => {==}, no)
  %Safe.all_attacks(board, who, b) : {Bool.not(_) == True{} : Bool}
  %B.scanned(t, 64n, 0, []) : {Bool.not(Safe.attacked(_, board, who, b)) == True{} : Bool}
  %Equal.sym(Bool, Safe.attacked(B.men(t), board, who, b), False{}, miss) :
    {Bool.not(_) == True{} : Bool}
  {==}

def cleared(+start: H.Cleared, +w: Bool, +b: U32,
    yes: {clear(prepare(start, w, C.King{}), w, b) == True{} : Bool}) ->
    {Bool.not(C.attacked(Pin.board(Pin.remaining(start)), 64n, Bool.not(w), b)) == True{} : Bool}:
  match start:
    case H.Full{_}: Empty.absurd({Bool.not(C.attacked(Pin.board(Pin.remaining(start)), 64n, Bool.not(w), b)) == True{} : Bool}, Move.absurd_bool(yes))
    case H.Slots{+s}:
      +who = Bool.not(w)
      +acc = read(who, Fixed.as3(s), 64n, 0, NoneSeen{})
      %Equal.sym(B.Board, H.cells(Pin.remaining(start)), Fixed.as3(s), Pin.unchanged(s)) :
        {Bool.not(C.attacked(B.expand(_), 64n, who, b)) == True{} : Bool}
      safe(Fixed.as3(s), who, b, Equal.trans(Bool, clear(acc, w, b), clear(prepare(start, w, C.King{}), w, b), True{},
        Equal.cong(Threat, Bool, t => clear(t, w, b), acc, prepare(start, w, C.King{}),
          Equal.sym(Threat, prepare(start, w, C.King{}), acc, prepared(s, w))), yes))

def other(+acc: Threat, +w: Bool, +v: Bool, +s: U32, +k: C.KindOfMan, +d: U32,
    no: {danger(insert(acc, Colors.same(v, Bool.not(w)), s, k), Bool.not(w), d) == False{} : Bool}) ->
    {C.owns(~C.is_king, w, C.Man{v, k}) == False{} : Bool}:
  match w v:
    case True{} True{}: absent(C.is_king(k), acc, False{}, d, no)
    case False{} False{}: absent(C.is_king(k), acc, True{}, d, no)
    case False{} True{}: {==}
    case True{} False{}: {==}

def Alone(acc: Threat, xs: S.Men, t: C.Board, +w: Bool, d: U32) -> Type:
  @+no:{danger(acc, Bool.not(w), d) == False{} : Bool} -> {Safe.kings(xs, S.occupied(t), t, w) == True{} : Bool}

def added(+acc: Threat, +xs: S.Men, +t: C.Board, +w: Bool, +d: U32, +v: Bool, +s: U32, +k: C.KindOfMan,
    valid: Alone(acc, xs, t, w, d),
    +no: {danger(insert(acc, Colors.same(v, Bool.not(w)), s, k), Bool.not(w), d) == False{} : Bool}) ->
    {Safe.kings(S.Man{s, v, k} <> xs, S.occupied(t), t, w) == True{} : Bool}:
  +who = Bool.not(w)
  +ours = C.owns(~C.is_king, w, C.Man{v, k})
  %Equal.sym(Bool, ours, False{}, other(acc, w, v, s, k, d, no)) :
    {Safe.king_safe(_, S.occupied(t), t, w, s) && Safe.kings(xs, S.occupied(t), t, w) == True{} : Bool}
  valid(previous(acc, Colors.same(v, who), s, k, who, d, no))

def alone(+w: Bool, +t: B.Board, +n: Nat, +s: U32, +acc: Threat, +xs: S.Men,
    +board: C.Board, +d: U32, valid: Alone(acc, xs, board, w, d)) ->
    Alone(gather(Bool.not(w), t, n, s, acc), B.collect(t, n, s, xs), board, w, d):
  match t n:
    case B.End{_} _: valid
    case B.Occupied{_, _, _, _} 0n: valid
    case B.Occupied{_, +v, +k, +r} 1n++j:
      +gap = B.gap(r)
      +on = Colors.same(v, Bool.not(w))
      alone(w, r, Nat.sub(j, gap), S.offset(Nat.min(j, gap), U32.inc(s)), insert(acc, on, s, k),
        S.Man{s, v, k} <> xs, board, d, added(acc, xs, board, w, d, v, s, k, valid))

def only(+t: B.Board, +w: Bool, +b: U32, yes: {clear(read(Bool.not(w), t, 64n, 0, NoneSeen{}), w, b) == True{} : Bool}) ->
    {Safe.safe(B.expand(t), w) == True{} : Bool}:
  +board = B.expand(t)
  +d = B.gap(t)
  +who = Bool.not(w)
  +no = K.not_true(danger(read(who, t, 64n, 0, NoneSeen{}), who, b), yes)
  %B.scanned(t, 64n, 0, []) : {Safe.kings(_, S.occupied(board), board, w) == True{} : Bool}
  alone(w, t, Nat.sub(64n, d), S.offset(Nat.min(64n, d), 0), NoneSeen{}, [], board, b, +_ => {==}, no)

def sole(+start: H.Cleared, +w: Bool, +b: U32,
    yes: {clear(prepare(start, w, C.King{}), w, b) == True{} : Bool}) ->
    {Check.safe(Pin.remaining(start), w) == True{} : Bool}:
  match start:
    case H.Full{_}: Empty.absurd({Check.safe(Pin.remaining(start), w) == True{} : Bool}, Move.absurd_bool(yes))
    case H.Slots{+s}:
      +t = Pin.remaining(start)
      +acc = read(Bool.not(w), Fixed.as3(s), 64n, 0, NoneSeen{})
      %Equal.sym(Bool, Check.safe(t, w), Safe.safe(Pin.board(t), w), Check.safe_exact(t, w)) : {_ == True{} : Bool}
      %Equal.sym(B.Board, H.cells(t), Fixed.as3(s), Pin.unchanged(s)) :
        {Safe.safe(B.expand(_), w) == True{} : Bool}
      only(Fixed.as3(s), w, b, Equal.trans(Bool, clear(acc, w, b), clear(prepare(start, w, C.King{}), w, b), True{},
        Equal.cong(Threat, Bool, a => clear(a, w, b), acc, prepare(start, w, C.King{}),
          Equal.sym(Threat, prepare(start, w, C.King{}), acc, prepared(s, w))), yes))
