import Base
import ../laws/move_rules.bend as C
import ../laws/laws.bend as L
import ./move_exact.bend as E
import ./three_man_moves_fast.bend as Fast

# Legality, board effects and move ordering are independent of the input
# halfmove clock. Only the child's halfmove field has to be reconstructed.
def clocked(p: C.Position, h: Nat) -> C.Position:
  match p:
    case C.Pos{board, w, rights, ep, _}: C.Pos{board, w, rights, ep, h}

def advance(+h: Nat, r: C.MoveResult) -> C.MoveResult:
  match r:
    case C.Played{m, p, +zero}: C.Played{m, clocked(p, C.next_clock(h, zero)), zero}

def rows(+h: Nat, xs: E.Rows) -> E.Rows:
  match xs:
    case Nil{}: []
    case r <> rest: advance(h, r) <> rows(h, rest)

def accepted(+h: Nat, +ok: Bool, +r: C.MoveResult) ->
    {rows(h, C.accept(ok, r)) == C.accept(ok, advance(h, r)) : E.Rows}:
  match ok:
    case False{}: {==}
    case True{}: {==}

def candidate(+board: C.Board, +w: Bool, +rights: U32, +ep: U32, +old: Nat, +h: Nat,
              +a: U32, +b: U32, +z: U32, +c: C.Cell) ->
    {rows(h, C.candidate(board, w, rights, ep, old, a, b, z, c)) == C.candidate(board, w, rights, ep, h, a, b, z, c) : E.Rows}:
  match c:
    case C.Vacant{}: {==}
    case C.Man{+color, +k}: accepted(h, C.permitted(board, w, rights, ep, a, b, z, color, k), C.result(board, w, rights, old, a, b, z, k))

def on_board(+ok: Bool, +board: C.Board, +w: Bool, +rights: U32, +ep: U32, +old: Nat, +h: Nat, +a: U32, +b: U32, +z: U32) ->
    {rows(h, C.on_board(ok, board, w, rights, ep, old, a, b, z)) == C.on_board(ok, board, w, rights, ep, h, a, b, z) : E.Rows}:
  match ok:
    case False{}: {==}
    case True{}: candidate(board, w, rights, ep, old, h, a, b, z, C.at(board, a))

def reference(+p: C.Position, +h: Nat, +m: C.Move) ->
    {rows(h, C.reference(p, m)) == C.reference(clocked(p, h), m) : E.Rows}:
  match p m:
    case C.Pos{+board, +w, +rights, +ep, +old} C.Step{+a, +b, +z}:
      on_board(U32.is_lt(a, 64) && U32.is_lt(b, 64), board, w, rights, ep, old, h, a, b, z)

def distribute(+h: Nat, +a: E.Rows, +b: E.Rows) -> {rows(h, E.append(a, b)) == E.append(rows(h, a), rows(h, b)) : E.Rows}:
  match a:
    case Nil{}: {==}
    case +x <> +t:
      Equal.cong(E.Rows, E.Rows, tail => advance(h, x) <> tail, rows(h, E.append(t, b)), E.append(rows(h, t), rows(h, b)), distribute(h, t, b))

def join(+h: Nat, +a: E.Rows, +b: E.Rows, +aa: E.Rows, +bb: E.Rows, lhs: {rows(h, a) == aa : E.Rows}, rhs: {rows(h, b) == bb : E.Rows}) ->
    {rows(h, E.append(a, b)) == E.append(aa, bb) : E.Rows}:
  %lhs : {rows(h, E.append(a, b)) == E.append(_, bb) : E.Rows}
  %rhs : {rows(h, E.append(a, b)) == E.append(rows(h, a), _) : E.Rows}
  distribute(h, a, b)

def promotions(+p: C.Position, +h: Nat, +a: U32, +b: U32, +n: Nat) ->
    {rows(h, E.promotions(p, a, b, n)) == E.promotions(clocked(p, h), a, b, n) : E.Rows}:
  match n:
    case 0n: {==}
    case 1n++i:
      +m = {C.Step{a, b, U32.from_nat(i)} : C.Move}
      +q = clocked(p, h)
      join(h, C.reference(p, m), E.promotions(p, a, b, i), C.reference(q, m), E.promotions(q, a, b, i),
        reference(p, h, m), promotions(p, h, a, b, i))

def destinations(+p: C.Position, +h: Nat, +a: U32, +n: Nat) ->
    {rows(h, E.destinations(p, a, n)) == E.destinations(clocked(p, h), a, n) : E.Rows}:
  match n:
    case 0n: {==}
    case 1n++i:
      +b = U32.from_nat(i)
      +q = clocked(p, h)
      join(h, E.promotions(p, a, b, 5n), E.destinations(p, a, i), E.promotions(q, a, b, 5n), E.destinations(q, a, i),
        promotions(p, h, a, b, 5n), destinations(p, h, a, i))

def sources(+p: C.Position, +h: Nat, +n: Nat) ->
    {rows(h, E.sources(p, n)) == E.sources(clocked(p, h), n) : E.Rows}:
  match n:
    case 0n: {==}
    case 1n++i:
      +a = U32.from_nat(i)
      +q = clocked(p, h)
      join(h, E.destinations(p, a, 64n), E.sources(p, i), E.destinations(q, a, 64n), E.sources(q, i),
        destinations(p, h, a, 64n), sources(p, h, i))

def moves(+p: C.Position, +h: Nat, +n: Nat) ->
    {rows(h, E.moves_to(p, n)) == E.moves_to(clocked(p, h), n) : E.Rows}:
  match p:
    case C.Pos{+b, +w, +r, +e, +old}: sources(C.Pos{b, w, r, e, old}, h, n)

def fast_moves(+p: C.Position, +h: Nat, +n: Nat) ->
    {rows(h, Fast.moves(p, n)) == Fast.moves(clocked(p, h), n) : E.Rows}:
  +q = clocked(p, h)
  %Equal.sym(E.Rows, Fast.moves(p, n), E.moves_to(p, n), Fast.exact(p, n)) :
    {rows(h, _) == Fast.moves(q, n) : E.Rows}
  %Equal.sym(E.Rows, Fast.moves(q, n), E.moves_to(q, n), Fast.exact(q, n)) :
    {rows(h, E.moves_to(p, n)) == _ : E.Rows}
  moves(p, h, n)

def clock_twice(+p: C.Position, +a: Nat, +b: Nat) -> {clocked(clocked(p, a), b) == clocked(p, b) : C.Position}:
  match p:
    case C.Pos{_, _, _, _, _}: {==}

def time(+p: C.Position, +h: Nat) -> {C.clock(clocked(p, h)) == h : Nat}:
  match p:
    case C.Pos{_, _, _, _, _}: {==}

def check_clock(+p: C.Position, +h: Nat) -> {L.in_check(clocked(p, h)) == L.in_check(p) : Bool}:
  match p:
    case C.Pos{_, _, _, _, _}: {==}

def empty_rows(+h: Nat, +xs: E.Rows) -> {L.no_moves(rows(h, xs)) == L.no_moves(xs) : Bool}:
  match xs:
    case Nil{}: {==}
    case _ <> _: {==}

def all_moves(+p: C.Position, +h: Nat) ->
    {rows(h, Fast.all_moves(p)) == Fast.all_moves(clocked(p, h)) : E.Rows}:
  +q = clocked(p, h)
  %Equal.sym(E.Rows, Fast.all_moves(p), Fast.moves(p, 64n), Fast.all_exact(p)) :
    {rows(h, _) == Fast.all_moves(q) : E.Rows}
  %Equal.sym(E.Rows, Fast.all_moves(q), Fast.moves(q, 64n), Fast.all_exact(q)) :
    {rows(h, Fast.moves(p, 64n)) == _ : E.Rows}
  fast_moves(p, h, 64n)
