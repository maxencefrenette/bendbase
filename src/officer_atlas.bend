import Base
import ../laws/move_rules.bend as C
import ./four_man_queue.bend as Queue
import ./four_man_index.bend as I
import ./four_man_symmetry.bend as X
import ./officer_geometry.bend as Geo
import ./board_symmetry.bend as S
import ./king_safety.bend as K
import ./small_address.bend as Short
import ./table_address.bend as A

# The same orbit of squares is visited for every officer pairing of a
# given shape. Verify the maps once per shape, independently of the moves
# and values. Equal king tags are reserved for castling and stay local.
def code(+k: U32) -> U32:
  +w = I.square(k, 1n)
  +a = U32.is_ge(C.file(w), 4)
  +b = U32.is_ge(C.rank(w), 4)
  swap = Queue.swap_axes(w, I.square(k, 7n), Queue.reflection(w))
  U32.or(U32.or(C.choose(a, 1, 0), C.choose(b, 2, 0)), C.choose(swap, 4, 0))

def transform(+owner: Bool, +w: Nat, raw: U32) -> U32:
  +f = code(raw)
  U32.xor(f, C.choose(I.flipped(owner, w) && S.bit(f, 4), 3, 0))

def frame(w: Nat, k: A.Key) -> U32: I.unpacked(w, A.low(k))
def representative(sort: Bool, raw: U32) -> U32: Queue.representative(raw, sort)
def label(sort: Bool, k: U32) -> U32: Queue.index(representative(sort, k))

def triangle(+raw: U32) -> Bool: Queue.triangle(I.square(raw, 1n), I.square(raw, 7n))

def primary(+sort: Bool, +raw: U32) -> Bool:
  triangle(raw) || U32.is_ne(U32.shrn(raw, 25n), 0) || Bool.not(Geo.occupancy(sort, raw))

def reuse(+sort: Bool, +w: Nat, +raw: U32, +other: U32) -> Bool:
  (triangle(other) && Geo.regular(sort, transform(True{}, w, raw), False{}, raw, other)) &&
    U32.is_eq(label(sort, raw), label(sort, other))

def inspect(direct: Bool, +sort: Bool, +w: Nat, +raw: U32) -> Bool:
  match direct:
    case True{}: Bool.not(Geo.occupancy(sort, raw))
    case False{}:
      +j = I.packed(w, representative(sort, raw))
      reuse(sort, w, raw, frame(w, Short.clip(w, A.small(j))))

def test(flip: Bool, +sort: Bool, +w: Nat, +raw: U32) -> Bool:
  match flip:
    case False{}: U32.is_eq(X.rights(raw), 0) && inspect(primary(sort, raw), sort, w, raw)
    case True{}: Geo.regular(sort, 2, True{}, I.turn_board(I.flipped(False{}, w), sort, raw), raw)

def block(+flip: Bool, +sort: Bool, +w: Nat, n: Nat, +bit: A.Key, +k: A.Key) -> Bool:
  match n:
    case 0n: test(flip, sort, w, frame(w, k))
    case 1n++d:
      +next = A.double(bit)
      a b = block(flip, sort, w, d, next, k) block(flip, sort, w, d, next, A.combine(k, bit))
      a && b

def applies(flip: Bool, n: Nat, +k: A.Key) -> Bool:
  match flip:
    case True{}: U32.is_ne(I.square(A.low(k), 1n), I.square(A.low(k), 7n))
    case False{}: Queue.skip(n, k)

def check(used: Bool, flip: Bool, sort: Bool, w: Nat, n: Nat, bit: A.Key, k: A.Key) -> Bool:
  match used:
    case True{}: block(flip, sort, w, n, bit, k)
    case False{}: True{}

def verify(+flip: Bool, +sort: Bool, +w: Nat, low: Nat, +n: Nat, +bit: A.Key, +k: A.Key) -> Bool:
  match low n:
    case 0n _: check(applies(flip, n, k), flip, sort, w, n, bit, k)
    case 1n+_ 0n: True{}
    case 1n++i 1n++d:
      +next = A.double(bit)
      a b = verify(flip, sort, w, i, d, next, k) verify(flip, sort, w, i, d, next, A.combine(k, bit))
      a && b

def group(flip: Bool, sort: Bool, +w: Nat) -> Bool:
  verify(flip, sort, w, 13n, w, A.one(), A.zero())

# A disabled shortcut still performs its usual per-table check.
def Valid(enabled: Bool, condition: Bool) -> Data:
  match enabled:
    case False{}: Unit
    case True{}: {condition == True{} : Bool}

def left(+e: Bool, +l: Bool, +r: Bool, both: Valid(e, l && r)) -> Valid(e, l):
  match e:
    case False{}: Unit{}
    case True{}: K.and_left(l, r, both)

def right(+e: Bool, +l: Bool, +r: Bool, both: Valid(e, l && r)) -> Valid(e, r):
  match e:
    case False{}: Unit{}
    case True{}: K.and_right(l, r, both)

def enabled(+e: Bool) -> Valid(e, True{}):
  match e:
    case False{}: Unit{}
    case True{}: {==}

def valid(+e: Bool) -> Valid(e, e):
  match e:
    case False{}: Unit{}
    case True{}: {==}

type Checks is Data:
  Local{}
  Common{distinct: Bool, ordered: Bool, reflected: Bool, reflected_ordered: Bool}

def prepare(+w: Nat) -> Checks:
  plain sorted = group(False{}, False{}, w) group(False{}, True{}, w)
  other reverse = group(True{}, False{}, w) group(True{}, True{}, w)
  Common{plain, sorted, other, reverse}

def use(checks: Checks, flip: Bool, sorted: Bool) -> Bool:
  match checks flip sorted:
    case Local{} _ _: False{}
    case Common{a, _, _, _} False{} False{}: a
    case Common{_, b, _, _} False{} True{}: b
    case Common{_, _, c, _} True{} False{}: c
    case Common{_, _, _, d} True{} True{}: d

def Good(+w: Nat, c: Checks) -> Data:
  match c:
    case Local{}: Unit
    case Common{a, b, c, d}:
      Sigma<&2, &2, Valid(a, group(False{}, False{}, w)), _ =>
        Sigma<&2, &2, Valid(b, group(False{}, True{}, w)), _ =>
          Sigma<&2, &2, Valid(c, group(True{}, False{}, w)), _ => Valid(d, group(True{}, True{}, w))>>>

def prepared(+w: Nat) -> Good(w, prepare(w)):
  (valid(group(False{}, False{}, w)), (valid(group(False{}, True{}, w)), (valid(group(True{}, False{}, w)), valid(group(True{}, True{}, w)))))

def selected(+w: Nat, +c: Checks, +flip: Bool, +sort: Bool, good: Good(w, c)) ->
    Valid(use(c, flip, sort), group(flip, sort, w)):
  match c flip sort:
    case Local{} _ _: Unit{}
    case Common{_, _, _, _} False{} False{}:
      (a, _) = good
      a
    case Common{_, _, _, _} False{} True{}:
      (_, (b, _)) = good
      b
    case Common{_, _, _, _} True{} False{}:
      (_, (_, (c, _))) = good
      c
    case Common{_, _, _, _} True{} True{}:
      (_, (_, (_, d))) = good
      d
