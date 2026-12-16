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

type Squares is Data:
  End{}
  Aim{b: U32, mask: M.Mask, ray: Maybe<&2, M.Mask>, rest: Squares}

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
    case True{}: Aim{b, M.square(b), ray(k, a, b), acc}

def candidates(n: Nat, +k: Rule, +a: U32, acc: Squares) -> Squares:
  match n:
    case 0n: acc
    case 1n++i:
      +b = U32.from_nat(i)
      candidates(i, k, a, prepend(k, a, b, acc, shape(k, a, b)))

type Page is Data:
  Page{knight: Squares, bishop: Squares, rook: Squares, queen: Squares, wk: Squares, bk: Squares, wp: Squares, bp: Squares}

def page(+n: Nat, +a: U32) -> Page:
  Page{candidates(n, Knight{}, a, End{}), candidates(n, Bishop{}, a, End{}), candidates(n, Rook{}, a, End{}), candidates(n, Queen{}, a, End{}),
       candidates(n, King{True{}, 0}, a, End{}), candidates(n, King{False{}, 0}, a, End{}), candidates(n, Pawn{True{}}, a, End{}), candidates(n, Pawn{False{}}, a, End{})}

type Table is Data:
  Empty{}
  Leaf{source: U32, targets: Page}
  Fork{a: Table, b: Table, c: Table, d: Table, e: Table, f: Table, g: Table, h: Table}

def Good(+n: Nat, t: Table) -> Data:
  match t:
    case Empty{}: Unit
    case Leaf{a, p}: {p == page(n, a) : Page}
    case Fork{a, b, c, d, e, f, g, h}: Sigma<&2, &2, Sigma<&2, &2, Sigma<&2, &2, Good(n, a), _ => Good(n, b)>, _ => Sigma<&2, &2, Good(n, c), _ => Good(n, d)>>, _ => Sigma<&2, &2, Sigma<&2, &2, Good(n, e), _ => Good(n, f)>, _ => Sigma<&2, &2, Good(n, g), _ => Good(n, h)>>>

def fill(d: Nat, +n: Nat, +a: U32, +bit: U32) -> Table:
  match d:
    case 0n: Leaf{a, page(n, a)}
    case 1n++i:
      +next = U32.shln(bit,3n)
      Fork{fill(i,n,U32.or(a,U32.mul(0,bit)),next),
           fill(i,n,U32.or(a,U32.mul(1,bit)),next),
           fill(i,n,U32.or(a,U32.mul(2,bit)),next),
           fill(i,n,U32.or(a,U32.mul(3,bit)),next),
           fill(i,n,U32.or(a,U32.mul(4,bit)),next),
           fill(i,n,U32.or(a,U32.mul(5,bit)),next),
           fill(i,n,U32.or(a,U32.mul(6,bit)),next),
           fill(i,n,U32.or(a,U32.mul(7,bit)),next)}

def built(+d: Nat, +n: Nat, +a: U32, +bit: U32) -> Good(n, fill(d, n, a, bit)):
  match d:
    case 0n: {==}
    case 1n++i:
      +next = U32.shln(bit,3n)
      (((built(i,n,U32.or(a,U32.mul(0,bit)),next), built(i,n,U32.or(a,U32.mul(1,bit)),next)),
       (built(i,n,U32.or(a,U32.mul(2,bit)),next), built(i,n,U32.or(a,U32.mul(3,bit)),next))), ((built(i,n,U32.or(a,U32.mul(4,bit)),next), built(i,n,U32.or(a,U32.mul(5,bit)),next)),
       (built(i,n,U32.or(a,U32.mul(6,bit)),next), built(i,n,U32.or(a,U32.mul(7,bit)),next))))

def depth(d: Nat) -> Nat: Nat.div(Nat.add(d,2n),3n)
def table(d: Nat) -> Table: fill(depth(d), 64n, 0, 1)
def valid(+d: Nat) -> Good(64n, table(d)): built(depth(d), 64n, 0, 1)

# Keep the page borrowed while visiting the destinations. Returning a
# shared list from the search would copy its spine in the move loop.
def fresh(~X: Data, ~Y: Data, ~use: X -> Squares -> Y -> Y, x: X, n: Nat, k: Rule, a: U32, acc: Y) -> Y:
  xs = candidates(n, k, a, End{})
  use(x, xs, acc)

def royal(~X: Data, ~Y: Data, ~use: X -> Squares -> Y -> Y, x: X, n: Nat, w: Bool, r: U32, a: U32, xs: Squares, none: Bool, acc: Y) -> Y:
  match none:
    case True{}: use(x, xs, acc)
    case False{}: fresh(~X, ~Y, ~use, x, n, King{w, r}, a, acc)

def royal_exact(~X: Data, ~Y: Data, ~use: X -> Squares -> Y -> Y, +x: X, +n: Nat, +w: Bool, +r: U32, +a: U32, +none: Bool, +acc: Y,
                eq: {U32.is_eq(r, 0) == none : Bool}) ->
    {royal(~X, ~Y, ~use, x, n, w, r, a, candidates(n, King{w, 0}, a, End{}), none, acc) == use(x, candidates(n, King{w, r}, a, End{}), acc) : Y}:
  match none:
    case False{}: {==}
    case True{}: Equal.cong(U32, Y, i => use(x, candidates(n, King{w, i}, a, End{}), acc), 0, r, Equal.sym(U32, r, 0, Move.eq_u32(r, 0, eq)))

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
    {read(~X, ~Y, ~use, x, n, k, a, page(n, a), acc) == use(x, candidates(n, k, a, End{}), acc) : Y}:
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
    {choose(~X, ~Y, ~use, x, same, n, k, a, p, acc) == use(x, candidates(n, k, a, End{}), acc) : Y}:
  match same:
    case False{}: {==}
    case True{}:
      %Equal.sym(Page, p, page(n, b), good) : {read(~X, ~Y, ~use, x, n, k, a, _, acc) == use(x, candidates(n, k, a, End{}), acc) : Y}
      %Move.eq_u32(a, b, eq) : {read(~X, ~Y, ~use, x, n, k, a, page(n, _), acc) == use(x, candidates(n, k, a, End{}), acc) : Y}
      read_exact(~X, ~Y, ~use, x, n, k, a, acc)

type Lane is Data:
  Slot0{}
  Slot1{}
  Slot2{}
  Slot3{}
  Slot4{}
  Slot5{}
  Slot6{}
  Slot7{}

def code(j: U32) -> Lane:
  match j:
    case 0: Slot0{}
    case 1: Slot1{}
    case 2: Slot2{}
    case 3: Slot3{}
    case 4: Slot4{}
    case 5: Slot5{}
    case 6: Slot6{}
    case _: Slot7{}

def lane(i: U32) -> Lane: code(U32.and(i, 7))

def seek(~X: Data, ~Y: Data, ~use: X -> Squares -> Y -> Y, x: X, t: Table, n: Nat, k: Rule, +a: U32, i: U32, high: Lane, acc: Y) -> Y:
  match t high:
    case Empty{} _: fresh(~X, ~Y, ~use, x, n, k, a, acc)
    case Leaf{b, p} _: choose(~X, ~Y, ~use, x, U32.is_eq(a, b), n, k, a, p, acc)
    case Fork{+child, _, _, _, _, _, _, _} Slot0{}:
      +j = U32.shrn(i,3n)
      seek(~X,~Y,~use,x,child,n,k,a,j,lane(j),acc)
    case Fork{_, +child, _, _, _, _, _, _} Slot1{}:
      +j = U32.shrn(i,3n)
      seek(~X,~Y,~use,x,child,n,k,a,j,lane(j),acc)
    case Fork{_, _, +child, _, _, _, _, _} Slot2{}:
      +j = U32.shrn(i,3n)
      seek(~X,~Y,~use,x,child,n,k,a,j,lane(j),acc)
    case Fork{_, _, _, +child, _, _, _, _} Slot3{}:
      +j = U32.shrn(i,3n)
      seek(~X,~Y,~use,x,child,n,k,a,j,lane(j),acc)
    case Fork{_, _, _, _, +child, _, _, _} Slot4{}:
      +j = U32.shrn(i,3n)
      seek(~X,~Y,~use,x,child,n,k,a,j,lane(j),acc)
    case Fork{_, _, _, _, _, +child, _, _} Slot5{}:
      +j = U32.shrn(i,3n)
      seek(~X,~Y,~use,x,child,n,k,a,j,lane(j),acc)
    case Fork{_, _, _, _, _, _, +child, _} Slot6{}:
      +j = U32.shrn(i,3n)
      seek(~X,~Y,~use,x,child,n,k,a,j,lane(j),acc)
    case Fork{_, _, _, _, _, _, _, +child} Slot7{}:
      +j = U32.shrn(i,3n)
      seek(~X,~Y,~use,x,child,n,k,a,j,lane(j),acc)

def sought(~X: Data, ~Y: Data, ~use: X -> Squares -> Y -> Y, +x: X, +t: Table, +n: Nat, +k: Rule, +a: U32, +i: U32, +high: Lane, +acc: Y,
           good: Good(n, t)) ->
    {seek(~X, ~Y, ~use, x, t, n, k, a, i, high, acc) == use(x, candidates(n, k, a, End{}), acc) : Y}:
  match t high:
    case Empty{} _: {==}
    case Leaf{+b, +p} _: chosen(~X, ~Y, ~use, x, U32.is_eq(a, b), n, k, a, b, p, acc, good, {==})
    case Fork{+child, _, _, _, _, _, _, _} Slot0{}:
      (((path, _), _), _) = good
      +j = U32.shrn(i,3n)
      sought(~X,~Y,~use,x,child,n,k,a,j,lane(j),acc,path)
    case Fork{_, +child, _, _, _, _, _, _} Slot1{}:
      (((_, path), _), _) = good
      +j = U32.shrn(i,3n)
      sought(~X,~Y,~use,x,child,n,k,a,j,lane(j),acc,path)
    case Fork{_, _, +child, _, _, _, _, _} Slot2{}:
      ((_, (path, _)), _) = good
      +j = U32.shrn(i,3n)
      sought(~X,~Y,~use,x,child,n,k,a,j,lane(j),acc,path)
    case Fork{_, _, _, +child, _, _, _, _} Slot3{}:
      ((_, (_, path)), _) = good
      +j = U32.shrn(i,3n)
      sought(~X,~Y,~use,x,child,n,k,a,j,lane(j),acc,path)
    case Fork{_, _, _, _, +child, _, _, _} Slot4{}:
      (_, ((path, _), _)) = good
      +j = U32.shrn(i,3n)
      sought(~X,~Y,~use,x,child,n,k,a,j,lane(j),acc,path)
    case Fork{_, _, _, _, _, +child, _, _} Slot5{}:
      (_, ((_, path), _)) = good
      +j = U32.shrn(i,3n)
      sought(~X,~Y,~use,x,child,n,k,a,j,lane(j),acc,path)
    case Fork{_, _, _, _, _, _, +child, _} Slot6{}:
      (_, (_, (path, _))) = good
      +j = U32.shrn(i,3n)
      sought(~X,~Y,~use,x,child,n,k,a,j,lane(j),acc,path)
    case Fork{_, _, _, _, _, _, _, +child} Slot7{}:
      (_, (_, (_, path))) = good
      +j = U32.shrn(i,3n)
      sought(~X,~Y,~use,x,child,n,k,a,j,lane(j),acc,path)

# A lookup chooses its squares independently of the consumer. This lets
# the inline and sparse move scans share exactly the same borrowed page.
def chosen_squares(t: Table, n: Nat, k: Rule, a: U32, i: U32, high: Lane) -> Squares:
  seek(~Unit,~Squares,~(u => bs => z => bs),Unit{},t,n,k,a,i,high,End{})

def choice_king(~X: Data, ~Y: Data, ~use: X -> Squares -> Y -> Y, +x: X, +n: Nat, +w: Bool, +r: U32,
    +a: U32, +xs: Squares, +none: Bool, +z: Y) ->
    {royal(~X,~Y,~use,x,n,w,r,a,xs,none,z) == use(x,royal(~Unit,~Squares,~(u => bs => v => bs),Unit{},n,w,r,a,xs,none,End{}),z) : Y}:
  match none:
    case True{}: {==}
    case False{}: {==}

def choice_read(~X: Data, ~Y: Data, ~use: X -> Squares -> Y -> Y, +x: X, +n: Nat, +k: Rule, +a: U32, +p: Page, +z: Y) ->
    {read(~X,~Y,~use,x,n,k,a,p,z) == use(x,read(~Unit,~Squares,~(u => bs => v => bs),Unit{},n,k,a,p,End{}),z) : Y}:
  match k p:
    case Knight{} Page{_,_,_,_,_,_,_,_}: {==}
    case Bishop{} Page{_,_,_,_,_,_,_,_}: {==}
    case Rook{} Page{_,_,_,_,_,_,_,_}: {==}
    case Queen{} Page{_,_,_,_,_,_,_,_}: {==}
    case King{True{},+r} Page{_,_,_,_,+xs,_,_,_}: choice_king(~X,~Y,~use,x,n,True{},r,a,xs,U32.is_eq(r,0),z)
    case King{False{},+r} Page{_,_,_,_,_,+xs,_,_}: choice_king(~X,~Y,~use,x,n,False{},r,a,xs,U32.is_eq(r,0),z)
    case Pawn{True{}} Page{_,_,_,_,_,_,_,_}: {==}
    case Pawn{False{}} Page{_,_,_,_,_,_,_,_}: {==}

def choice_page(~X: Data, ~Y: Data, ~use: X -> Squares -> Y -> Y, +x: X, +same: Bool, +n: Nat, +k: Rule, +a: U32, +p: Page, +z: Y) ->
    {choose(~X,~Y,~use,x,same,n,k,a,p,z) == use(x,choose(~Unit,~Squares,~(u => bs => v => bs),Unit{},same,n,k,a,p,End{}),z) : Y}:
  match same:
    case True{}: choice_read(~X,~Y,~use,x,n,k,a,p,z)
    case False{}: {==}

def choice(~X: Data, ~Y: Data, ~use: X -> Squares -> Y -> Y, +x: X, +t: Table, +n: Nat, +k: Rule, +a: U32, +i: U32, +high: Lane, +z: Y) ->
    {seek(~X,~Y,~use,x,t,n,k,a,i,high,z) == use(x,chosen_squares(t,n,k,a,i,high),z) : Y}:
  match t high:
    case Empty{} _: {==}
    case Leaf{+b,+p} _: choice_page(~X,~Y,~use,x,U32.is_eq(a,b),n,k,a,p,z)
    case Fork{+child, _, _, _, _, _, _, _} Slot0{}:
      +j = U32.shrn(i,3n)
      choice(~X,~Y,~use,x,child,n,k,a,j,lane(j),z)
    case Fork{_, +child, _, _, _, _, _, _} Slot1{}:
      +j = U32.shrn(i,3n)
      choice(~X,~Y,~use,x,child,n,k,a,j,lane(j),z)
    case Fork{_, _, +child, _, _, _, _, _} Slot2{}:
      +j = U32.shrn(i,3n)
      choice(~X,~Y,~use,x,child,n,k,a,j,lane(j),z)
    case Fork{_, _, _, +child, _, _, _, _} Slot3{}:
      +j = U32.shrn(i,3n)
      choice(~X,~Y,~use,x,child,n,k,a,j,lane(j),z)
    case Fork{_, _, _, _, +child, _, _, _} Slot4{}:
      +j = U32.shrn(i,3n)
      choice(~X,~Y,~use,x,child,n,k,a,j,lane(j),z)
    case Fork{_, _, _, _, _, +child, _, _} Slot5{}:
      +j = U32.shrn(i,3n)
      choice(~X,~Y,~use,x,child,n,k,a,j,lane(j),z)
    case Fork{_, _, _, _, _, _, +child, _} Slot6{}:
      +j = U32.shrn(i,3n)
      choice(~X,~Y,~use,x,child,n,k,a,j,lane(j),z)
    case Fork{_, _, _, _, _, _, _, +child} Slot7{}:
      +j = U32.shrn(i,3n)
      choice(~X,~Y,~use,x,child,n,k,a,j,lane(j),z)
