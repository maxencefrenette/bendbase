import Base
import ../laws/move_rules.bend as Chess

# In KvK the moving king is at a and its opponent at b. King attacks do
# not depend on color or intervening pieces (see Chess.attacks_from).
def attacks(a: U32, b: U32) -> Bool:
  Chess.attacks_from([], True{}, Chess.King{}, a, b)

# Comparing two coordinates in reverse reverses their ordering. Equal
# comparisons carry equality of the underlying words.
def OrderFact(-n: Nat, -a: Word(n), -b: Word(n), c: Cmp, d: Cmp) -> Type:
  match c d:
    case LT{} GT{}: Unit
    case GT{} LT{}: Unit
    case EQ{} EQ{}: {a == b : Word(n)}
    case _ _: Empty

def equal_tail(+n: Nat, +a: Word(n), +b: Word(n), +x: Bool, +y: Bool, eq: {a == b : Word(n)}) ->
    OrderFact(1n+n, WCon{x, a}, WCon{y, b}, Bool.cmp(x, y), Bool.cmp(y, x)):
  match x y:
    case False{} False{}:
      %eq : {WCon{False{}, a} == WCon{False{}, _} : Word(1n+n)}
      {==}
    case False{} True{}: Unit{}
    case True{} False{}: Unit{}
    case True{} True{}:
      %eq : {WCon{True{}, a} == WCon{True{}, _} : Word(1n+n)}
      {==}

def next_order(+n: Nat, +a: Word(n), +b: Word(n), +x: Bool, +y: Bool, +c: Cmp, +d: Cmp,
               fact: OrderFact(n, a, b, c, d)) ->
    OrderFact(1n+n, WCon{x, a}, WCon{y, b}, Word.cmp.fin(x, y, c), Word.cmp.fin(y, x, d)):
  match c d:
    case LT{} GT{}: Unit{}
    case GT{} LT{}: Unit{}
    case EQ{} EQ{}: equal_tail(n, a, b, x, y, fact)
    case LT{} LT{}:
      match fact:
    case LT{} EQ{}:
      match fact:
    case GT{} GT{}:
      match fact:
    case GT{} EQ{}:
      match fact:
    case EQ{} LT{}:
      match fact:
    case EQ{} GT{}:
      match fact:

def word_order(+n: Nat, +a: Word(n), +b: Word(n)) ->
    OrderFact(n, a, b, Word.cmp(n, a, b), Word.cmp(n, b, a)):
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}: {==}
    case 1n++p:
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          next_order(p, at, bt, x, y, Word.cmp(p, at, bt), Word.cmp(p, bt, at), word_order(p, at, bt))

def gap(+x: U32, +y: U32, +c: Cmp) -> U32:
  (Bool.pick(U32, Cmp.is_lt(c), y, x) - Bool.pick(U32, Cmp.is_lt(c), x, y) : U32)

def reverse_gap(+a: Word(32n), +b: Word(32n), +c: Cmp, +d: Cmp, fact: OrderFact(32n, a, b, c, d)) ->
    {gap(U32{a}, U32{b}, c) == gap(U32{b}, U32{a}, d) : U32}:
  match c d:
    case LT{} GT{}: {==}
    case GT{} LT{}: {==}
    case EQ{} EQ{}:
      %fact : {gap(U32{a}, U32{_}, EQ{}) == gap(U32{_}, U32{a}, EQ{}) : U32}
      {==}
    case LT{} LT{}:
      match fact:
    case LT{} EQ{}:
      match fact:
    case GT{} GT{}:
      match fact:
    case GT{} EQ{}:
      match fact:
    case EQ{} LT{}:
      match fact:
    case EQ{} GT{}:
      match fact:

def delta_symmetric(+a: U32, +b: U32) -> {Chess.delta(a, b) == Chess.delta(b, a) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      reverse_gap(x, y, Word.cmp(32n, x, y), Word.cmp(32n, y, x), word_order(32n, x, y))

def attack_symmetric(+a: U32, +b: U32) -> {attacks(a, b) == attacks(b, a) : Bool}:
  %delta_symmetric(Chess.file(a), Chess.file(b)) :
    {attacks(a, b) == U32.is_eq(U32.max(_, Chess.delta(Chess.rank(b), Chess.rank(a))), 1) : Bool}
  %delta_symmetric(Chess.rank(a), Chess.rank(b)) :
    {attacks(a, b) == U32.is_eq(U32.max(Chess.delta(Chess.file(a), Chess.file(b)), _), 1) : Bool}
  {==}

# An index into the very same countdown that Chess.king_safe and
# Chess.attacked scan. None denotes square n-1; Some steps down.
def Index(n: Nat) -> Data:
  match n:
    case 0n: Empty
    case 1n+p: Maybe<&2, Index(p)>

def square(+n: Nat, i: Index(n)) -> U32:
  match n:
    case 0n:
      match i:
    case 1n++p:
      match i:
        case None{}: U32.from_nat(p)
        case Some{j}: square(p, j)

def and_left(+a: Bool, +b: Bool, both: {a && b == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case False{}: both
    case True{}: {==}

def false_case(+b: Bool, bad: {False{} == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: Equal.sym(Bool, False{}, True{}, bad)

def and_right(+a: Bool, +b: Bool, both: {a && b == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: both
    case False{}:
      match b:
        case False{}: both
        case True{}: {==}

def or_left(+a: Bool, +b: Bool, neither: {a || b == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: neither

def or_right(+a: Bool, +b: Bool, neither: {a || b == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}: neither
    case True{}: false_case(b, Equal.sym(Bool, True{}, False{}, neither))

def clear_square(+board: Chess.Board, +w: Bool, +s: U32) -> Bool:
  Bool.not(Chess.owns(~Chess.is_king, w, Chess.at(board, s))) || Bool.not(Chess.attacked(board, 64n, Bool.not(w), s))

def safe_at(+n: Nat, +i: Index(n), +board: Chess.Board, +w: Bool, safe: {Chess.king_safe(n, board, w) == True{} : Bool}) ->
    {clear_square(board, w, square(n, i)) == True{} : Bool}:
  match n:
    case 0n:
      match i:
    case 1n++p:
      match i:
        case None{}: and_left(clear_square(board, w, U32.from_nat(p)), Chess.king_safe(p, board, w), safe)
        case Some{j}: safe_at(p, j, board, w, and_right(clear_square(board, w, U32.from_nat(p)), Chess.king_safe(p, board, w), safe))

def attacker_at(+board: Chess.Board, +w: Bool, +a: U32, b: U32) -> Bool:
  Chess.attacker(board, w, a, b, Chess.at(board, a))

def no_attacker_at(+n: Nat, +i: Index(n), +head: Chess.Cell, +tail: Chess.Board, +w: Bool, +b: U32,
                   safe: {Chess.attacked(head <> tail, n, w, b) == False{} : Bool}) ->
    {attacker_at(head <> tail, w, square(n, i), b) == False{} : Bool}:
  match n:
    case 0n:
      match i:
    case 1n++p:
      match i:
        case None{}: or_left(attacker_at(head <> tail, w, U32.from_nat(p), b), Chess.attacked(head <> tail, p, w, b), safe)
        case Some{j}: no_attacker_at(p, j, head, tail, w, b, or_right(attacker_at(head <> tail, w, U32.from_nat(p), b), Chess.attacked(head <> tail, p, w, b), safe))

def no_attacker_on_board(+board: Chess.Board, +i: Index(64n), +w: Bool, +b: U32,
                         safe: {Chess.attacked(board, 64n, w, b) == False{} : Bool}) ->
    {attacker_at(board, w, square(64n, i), b) == False{} : Bool}:
  match board:
    case Nil{}: {==}
    case cell <> tail: no_attacker_at(64n, i, cell, tail, w, b, safe)

def not_true(+b: Bool, neg: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: Equal.sym(Bool, False{}, True{}, neg)

def replace_king(+board: Chess.Board, +w: Bool, +b: U32, occupant: {Chess.at(board, b) == Chess.Man{w, Chess.King{}} : Chess.Cell},
                 clear: {clear_square(board, w, b) == True{} : Bool}) ->
    {Bool.not(Chess.owns(~Chess.is_king, w, Chess.Man{w, Chess.King{}})) || Bool.not(Chess.attacked(board, 64n, Bool.not(w), b)) == True{} : Bool}:
  %occupant : {Bool.not(Chess.owns(~Chess.is_king, w, _)) || Bool.not(Chess.attacked(board, 64n, Bool.not(w), b)) == True{} : Bool}
  clear

def king_clear(+board: Chess.Board, +w: Bool, +b: U32, occupant: {Chess.at(board, b) == Chess.Man{w, Chess.King{}} : Chess.Cell},
               clear: {clear_square(board, w, b) == True{} : Bool}) -> {Chess.attacked(board, 64n, Bool.not(w), b) == False{} : Bool}:
  match w:
    case True{}: not_true(Chess.attacked(board, 64n, False{}, b),
      replace_king(board, True{}, b, occupant, clear))
    case False{}: not_true(Chess.attacked(board, 64n, True{}, b),
      replace_king(board, False{}, b, occupant, clear))

def king_attack_false(+board: Chess.Board, +w: Bool, +a: U32, +b: U32,
                      occupant: {Chess.at(board, a) == Chess.Man{w, Chess.King{}} : Chess.Cell},
                      safe: {attacker_at(board, w, a, b) == False{} : Bool}) ->
    {Chess.attacker(board, w, a, b, Chess.Man{w, Chess.King{}}) == False{} : Bool}:
  %occupant : {Chess.attacker(board, w, a, b, _) == False{} : Bool}
  safe

def double_not(+b: Bool) -> {Bool.not(Bool.not(b)) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def king_attacks(+board: Chess.Board, +w: Bool, +a: U32, +b: U32) ->
    {Chess.attacker(board, w, a, b, Chess.Man{w, Chess.King{}}) == attacks(a, b) : Bool}:
  match w:
    case True{}: {==}
    case False{}: {==}

def safe_from_mover(+board: Chess.Board, +w: Bool, +b: U32,
                    safe: {Chess.attacked(board, 64n, Bool.not(Bool.not(w)), b) == False{} : Bool}) ->
    {Chess.attacked(board, 64n, w, b) == False{} : Bool}:
  %double_not(w) : {Chess.attacked(board, 64n, _, b) == False{} : Bool}
  safe

# The board reference requires the king of the side that just moved to be safe.
def apart(+board: Chess.Board, +white: Bool, +a: Index(64n), +b: Index(64n),
               mover: {Chess.at(board, square(64n, a)) == Chess.Man{white, Chess.King{}} : Chess.Cell},
               other: {Chess.at(board, square(64n, b)) == Chess.Man{Bool.not(white), Chess.King{}} : Chess.Cell},
               legal: {Chess.king_safe(64n, board, Bool.not(white)) == True{} : Bool}) ->
    {attacks(square(64n, a), square(64n, b)) == False{} : Bool}:
  +src = square(64n, a)
  +dst = square(64n, b)
  clear = safe_at(64n, b, board, Bool.not(white), legal)
  safe = safe_from_mover(board, white, dst, king_clear(board, Bool.not(white), dst, other, clear))
  absent = no_attacker_on_board(board, a, white, dst, safe)
  %king_attacks(board, white, src, dst) : {_ == False{} : Bool}
  king_attack_false(board, white, src, dst, mover, absent)
