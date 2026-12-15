import Base
import ./ray_masks.bend as M
import ../laws/move_rules.bend as C
import ./board_attacks.bend as Dense
import ./kvk_move.bend as Move

# Candidate destinations depend only on the piece and its square. Kings
# with live castling rights use the ordinary filter, including both rooks.
type Rule is Data:
  Knight{}
  Bishop{}
  Rook{}
  Queen{}
  King{white: Bool, rights: U32}
  Pawn{white: Bool}

def rule(w: Bool, r: U32, k: C.KindOfMan) -> Rule:
  match k:
    case C.Knight{}: Knight{}
    case C.Bishop{}: Bishop{}
    case C.Rook{}: Rook{}
    case C.Queen{}: Queen{}
    case C.King{}: King{w, r}
    case C.Pawn{}: Pawn{w}

def shape(k: Rule, +a: U32, +b: U32) -> Bool:
  match k:
    case Knight{}: U32.is_eq(U32.mul(C.delta(C.file(a), C.file(b)), C.delta(C.rank(a), C.rank(b))), 2)
    case Bishop{}: Dense.diagonal(a, b)
    case Rook{}: Dense.straight(a, b)
    case Queen{}: Dense.queen_line(a, b)
    case King{w, r}: U32.is_eq(U32.max(C.delta(C.file(a), C.file(b)), C.delta(C.rank(a), C.rank(b))), 1) || Dense.home_path(w, a, b, r)
    case Pawn{+w}:
      +straight = U32.is_eq(C.file(a), C.file(b))
      +step = C.advance(w, a, b, 1)
      double = U32.is_eq(C.rank(a), C.choose(w, 1, 6)) && C.advance(w, a, b, 2)
      straight && (step || double) || (U32.is_eq(C.delta(C.file(a), C.file(b)), 1) && step)

type Target is Data:
  Aim{b: U32, ray: Maybe<&2, M.Mask>}

def Squares() -> Data: List<&2, Target>

# Keep this limit abstract in proofs about a particular target.
def limit(a: U32) -> Nat:
  match a:
    case U32{_}: 64n

def limit_exact(+a: U32) -> {limit(a) == 64n : Nat}:
  match a:
    case U32{_}: {==}

def ray(k: Rule, +a: U32, b: U32) -> Maybe<&2, M.Mask>:
  match k:
    case Bishop{}: M.hint(limit(a), a, b)
    case Rook{}: M.hint(limit(a), a, b)
    case Queen{}: M.hint(limit(a), a, b)
    case _: None{}

def prepend(k: Rule, a: U32, +b: U32, acc: Squares, on: Bool) -> Squares:
  match on:
    case False{}: acc
    case True{}: Aim{b, ray(k, a, b)} <> acc

def candidates(n: Nat, +k: Rule, +a: U32, acc: Squares) -> Squares:
  match n:
    case 0n: acc
    case 1n++i:
      +b = U32.from_nat(i)
      candidates(i, k, a, prepend(k, a, b, acc, shape(k, a, b)))

type Page is Data:
  Page{knight: Squares, bishop: Squares, rook: Squares, queen: Squares, wk: Squares, bk: Squares, wp: Squares, bp: Squares}

def page(+n: Nat, +a: U32) -> Page:
  Page{candidates(n, Knight{}, a, []), candidates(n, Bishop{}, a, []), candidates(n, Rook{}, a, []), candidates(n, Queen{}, a, []),
       candidates(n, King{True{}, 0}, a, []), candidates(n, King{False{}, 0}, a, []), candidates(n, Pawn{True{}}, a, []), candidates(n, Pawn{False{}}, a, [])}

type Table is Data:
  Empty{}
  Leaf{source: U32, targets: Page}
  Fork{l: Table, r: Table}

def Good(+n: Nat, t: Table) -> Data:
  match t:
    case Empty{}: Unit
    case Leaf{a, p}: {p == page(n, a) : Page}
    case Fork{l, r}: Sigma<&2, &2, Good(n, l), _ => Good(n, r)>

def fill(d: Nat, +n: Nat, +a: U32, +bit: U32) -> Table:
  match d:
    case 0n: Leaf{a, page(n, a)}
    case 1n++i:
      +next = U32.shl(bit)
      Fork{fill(i, n, a, next), fill(i, n, U32.or(a, bit), next)}

def built(+d: Nat, +n: Nat, +a: U32, +bit: U32) -> Good(n, fill(d, n, a, bit)):
  match d:
    case 0n: {==}
    case 1n++i:
      +next = U32.shl(bit)
      (built(i, n, a, next), built(i, n, U32.or(a, bit), next))

def table(d: Nat) -> Table: fill(d, 64n, 0, 1)
def valid(+d: Nat) -> Good(64n, table(d)): built(d, 64n, 0, 1)

# Keep the page borrowed while visiting the destinations. Returning a
# shared list from the search would copy its spine in the move loop.
def fresh(~X: Data, ~Y: Data, ~use: X -> Squares -> Y -> Y, x: X, n: Nat, k: Rule, a: U32, acc: Y) -> Y:
  xs = candidates(n, k, a, [])
  use(x, xs, acc)

def royal(~X: Data, ~Y: Data, ~use: X -> Squares -> Y -> Y, x: X, n: Nat, w: Bool, r: U32, a: U32, xs: Squares, none: Bool, acc: Y) -> Y:
  match none:
    case True{}: use(x, xs, acc)
    case False{}: fresh(~X, ~Y, ~use, x, n, King{w, r}, a, acc)

def royal_exact(~X: Data, ~Y: Data, ~use: X -> Squares -> Y -> Y, +x: X, +n: Nat, +w: Bool, +r: U32, +a: U32, +none: Bool, +acc: Y,
                eq: {U32.is_eq(r, 0) == none : Bool}) ->
    {royal(~X, ~Y, ~use, x, n, w, r, a, candidates(n, King{w, 0}, a, []), none, acc) == use(x, candidates(n, King{w, r}, a, []), acc) : Y}:
  match none:
    case False{}: {==}
    case True{}: Equal.cong(U32, Y, i => use(x, candidates(n, King{w, i}, a, []), acc), 0, r, Equal.sym(U32, r, 0, Move.eq_u32(r, 0, eq)))

def read(~X: Data, ~Y: Data, ~use: X -> Squares -> Y -> Y, x: X, n: Nat, k: Rule, a: U32, p: Page, acc: Y) -> Y:
  match k p:
    case Knight{} Page{xs, _, _, _, _, _, _, _}: use(x, xs, acc)
    case Bishop{} Page{_, xs, _, _, _, _, _, _}: use(x, xs, acc)
    case Rook{} Page{_, _, xs, _, _, _, _, _}: use(x, xs, acc)
    case Queen{} Page{_, _, _, xs, _, _, _, _}: use(x, xs, acc)
    case King{True{}, +r} Page{_, _, _, _, xs, _, _, _}: royal(~X, ~Y, ~use, x, n, True{}, r, a, xs, U32.is_eq(r, 0), acc)
    case King{False{}, +r} Page{_, _, _, _, _, xs, _, _}: royal(~X, ~Y, ~use, x, n, False{}, r, a, xs, U32.is_eq(r, 0), acc)
    case Pawn{True{}} Page{_, _, _, _, _, _, xs, _}: use(x, xs, acc)
    case Pawn{False{}} Page{_, _, _, _, _, _, _, xs}: use(x, xs, acc)

def read_exact(~X: Data, ~Y: Data, ~use: X -> Squares -> Y -> Y, +x: X, +n: Nat, +k: Rule, +a: U32, +acc: Y) ->
    {read(~X, ~Y, ~use, x, n, k, a, page(n, a), acc) == use(x, candidates(n, k, a, []), acc) : Y}:
  match k:
    case Knight{}: {==}
    case Bishop{}: {==}
    case Rook{}: {==}
    case Queen{}: {==}
    case Pawn{True{}}: {==}
    case Pawn{False{}}: {==}
    case King{True{}, +r}: royal_exact(~X, ~Y, ~use, x, n, True{}, r, a, U32.is_eq(r, 0), acc, {==})
    case King{False{}, +r}: royal_exact(~X, ~Y, ~use, x, n, False{}, r, a, U32.is_eq(r, 0), acc, {==})

def choose(~X: Data, ~Y: Data, ~use: X -> Squares -> Y -> Y, x: X, same: Bool, n: Nat, k: Rule, a: U32, p: Page, acc: Y) -> Y:
  match same:
    case False{}: fresh(~X, ~Y, ~use, x, n, k, a, acc)
    case True{}: read(~X, ~Y, ~use, x, n, k, a, p, acc)

def chosen(~X: Data, ~Y: Data, ~use: X -> Squares -> Y -> Y, +x: X, +same: Bool, +n: Nat, +k: Rule, +a: U32, +b: U32, +p: Page, +acc: Y,
           good: {p == page(n, b) : Page}, eq: {U32.is_eq(a, b) == same : Bool}) ->
    {choose(~X, ~Y, ~use, x, same, n, k, a, p, acc) == use(x, candidates(n, k, a, []), acc) : Y}:
  match same:
    case False{}: {==}
    case True{}:
      %Equal.sym(Page, p, page(n, b), good) : {read(~X, ~Y, ~use, x, n, k, a, _, acc) == use(x, candidates(n, k, a, []), acc) : Y}
      %Move.eq_u32(a, b, eq) : {read(~X, ~Y, ~use, x, n, k, a, page(n, _), acc) == use(x, candidates(n, k, a, []), acc) : Y}
      read_exact(~X, ~Y, ~use, x, n, k, a, acc)

def odd(i: U32) -> Bool: U32.is_ne(U32.and(i, 1), 0)

def seek(~X: Data, ~Y: Data, ~use: X -> Squares -> Y -> Y, x: X, t: Table, n: Nat, k: Rule, +a: U32, i: U32, high: Bool, acc: Y) -> Y:
  match t high:
    case Empty{} _: fresh(~X, ~Y, ~use, x, n, k, a, acc)
    case Leaf{b, p} _: choose(~X, ~Y, ~use, x, U32.is_eq(a, b), n, k, a, p, acc)
    case Fork{l, _} False{}:
      +j = U32.shr(i)
      seek(~X, ~Y, ~use, x, l, n, k, a, j, odd(j), acc)
    case Fork{_, r} True{}:
      +j = U32.shr(i)
      seek(~X, ~Y, ~use, x, r, n, k, a, j, odd(j), acc)

def sought(~X: Data, ~Y: Data, ~use: X -> Squares -> Y -> Y, +x: X, +t: Table, +n: Nat, +k: Rule, +a: U32, +i: U32, +high: Bool, +acc: Y,
           good: Good(n, t)) ->
    {seek(~X, ~Y, ~use, x, t, n, k, a, i, high, acc) == use(x, candidates(n, k, a, []), acc) : Y}:
  match t high:
    case Empty{} _: {==}
    case Leaf{+b, +p} _: chosen(~X, ~Y, ~use, x, U32.is_eq(a, b), n, k, a, b, p, acc, good, {==})
    case Fork{+l, _} False{}:
      (left, _) = good
      sought(~X, ~Y, ~use, x, l, n, k, a, U32.shr(i), odd(U32.shr(i)), acc, left)
    case Fork{_, +r} True{}:
      (_, right) = good
      sought(~X, ~Y, ~use, x, r, n, k, a, U32.shr(i), odd(U32.shr(i)), acc, right)
