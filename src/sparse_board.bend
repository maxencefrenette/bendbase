import Base
import ../laws/move_rules.bend as C
import ./occupied_squares.bend as S

# Empty runs make reads and writes proportional to the number of men.
# expand is the Board used by the laws and is erased from the hot path.
type Board is Data:
  End{}
  EmptyRun{count: Nat, tail: Board}
  Occupied{white: Bool, kind: C.KindOfMan, tail: Board}

def blanks(n: Nat, tail: C.Board) -> C.Board:
  match n:
    case 0n: tail
    case 1n+d: C.Vacant{} <> blanks(d, tail)

def expand(t: Board) -> C.Board:
  match t:
    case End{}: []
    case EmptyRun{n, rest}: blanks(n, expand(rest))
    case Occupied{w, k, rest}: C.Man{w, k} <> expand(rest)

def pad(n: Nat, t: Board) -> Board:
  match n t:
    case 0n b: b
    case 1n+j EmptyRun{d, tail}: EmptyRun{1n+Nat.add(j, d), tail}
    case 1n+j b: EmptyRun{1n+j, b}

def cell(c: C.Cell, t: Board) -> Board:
  match c:
    case C.Vacant{}: pad(1n, t)
    case C.Man{w, k}: Occupied{w, k, t}

def above(+n: Nat, +d: Nat, +t: C.Board) -> {blanks(Nat.add(n, d), t) == blanks(n, blanks(d, t)) : C.Board}:
  match n:
    case 0n: {==}
    case 1n++j: Equal.cong(C.Board, C.Board, b => C.Vacant{} <> b, blanks(Nat.add(j, d), t), blanks(j, blanks(d, t)), above(j, d, t))

def padded(+n: Nat, +t: Board) -> {expand(pad(n, t)) == blanks(n, expand(t)) : C.Board}:
  match n t:
    case 0n _: {==}
    case 1n+_ End{}: {==}
    case 1n++j EmptyRun{+d, +rest}:
      Equal.cong(C.Board, C.Board, b => C.Vacant{} <> b, blanks(Nat.add(j, d), expand(rest)), blanks(j, blanks(d, expand(rest))), above(j, d, expand(rest)))
    case 1n+_ Occupied{_, _, _}: {==}

def placed(+c: C.Cell, +t: Board) -> {expand(cell(c, t)) == c <> expand(t) : C.Board}:
  match c:
    case C.Vacant{}: padded(1n, t)
    case C.Man{_, _}: {==}

def skip(inside: Bool, rest: Unit -> C.Cell) -> C.Cell:
  match inside:
    case True{}: C.Vacant{}
    case False{}: rest(Unit{})

def choose(inside: Bool, a: Unit -> Board, b: Unit -> Board) -> Board:
  match inside:
    case True{}: a(Unit{})
    case False{}: b(Unit{})

def get(t: Board, +i: Nat) -> C.Cell:
  match t i:
    case End{} _: C.Vacant{}
    case Occupied{w, k, _} 0n: C.Man{w, k}
    case Occupied{_, _, rest} 1n+j: get(rest, j)
    case EmptyRun{+n, rest} +j: skip(Nat.is_lt(j, n), u => get(rest, Nat.sub(j, n)))

def at(t: Board, i: U32) -> C.Cell: get(t, U32.to_nat(i))

def write(t: Board, +i: Nat, +c: C.Cell) -> Board:
  match t i:
    case End{} _: End{}
    case Occupied{_, _, r} 0n: cell(c, r)
    case Occupied{w, k, r} 1n+j: Occupied{w, k, write(r, j, c)}
    case EmptyRun{+n, +r} +j:
      choose(Nat.is_lt(j, n), u => pad(j, cell(c, pad(Nat.sub(n, 1n+j), r))), u => pad(n, write(r, Nat.sub(j, n), c)))

def put(t: Board, i: U32, c: C.Cell) -> Board: write(t, U32.to_nat(i), c)

def blank_get(+n: Nat, +i: Nat, +tail: C.Board) ->
    {skip(Nat.is_lt(i, n), u => C.get_cell(List.get(&2, C.Cell, tail, Nat.sub(i, n)))) == C.get_cell(List.get(&2, C.Cell, blanks(n, tail), i)) : C.Cell}:
  match n i:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n++d 1n++j: blank_get(d, j, tail)

def skip_eq(+ok: Bool, f: Unit -> C.Cell, g: Unit -> C.Cell, eq: {f(Unit{}) == g(Unit{}) : C.Cell}) ->
    {skip(ok, f) == skip(ok, g) : C.Cell}:
  match ok:
    case True{}: {==}
    case False{}: eq

def read_exact(+t: Board, +i: Nat) -> {get(t, i) == C.get_cell(List.get(&2, C.Cell, expand(t), i)) : C.Cell}:
  match t i:
    case End{} _: {==}
    case Occupied{_, _, _} 0n: {==}
    case Occupied{_, _, +r} 1n++j: read_exact(r, j)
    case EmptyRun{+n, +r} +j:
      +off = Nat.sub(j, n)
      +value = C.get_cell(List.get(&2, C.Cell, expand(r), off))
      Equal.trans(C.Cell, get(t, j), skip(Nat.is_lt(j, n), u => value), C.get_cell(List.get(&2, C.Cell, expand(t), j)),
        skip_eq(Nat.is_lt(j, n), u => get(r, off), u => value, read_exact(r, off)), blank_get(n, j, expand(r)))

def at_exact(+t: Board, +s: U32) -> {at(t, s) == C.at(expand(t), s) : C.Cell}: read_exact(t, U32.to_nat(s))

def pick(on: Bool, a: Unit -> C.Board, b: Unit -> C.Board) -> C.Board:
  match on:
    case True{}: a(Unit{})
    case False{}: b(Unit{})

def skip_set(+n: Nat, +i: Nat, +c: C.Cell, +t: C.Board) -> C.Board:
  pick(Nat.is_lt(i, n), u => blanks(i, c <> blanks(Nat.sub(n, 1n+i), t)),
    u => blanks(n, List.set(&2, C.Cell, t, Nat.sub(i, n), c)))

def shift_pick(+on: Bool, a: Unit -> C.Board, b: Unit -> C.Board) ->
    {pick(on, u => C.Vacant{} <> a(Unit{}), u => C.Vacant{} <> b(Unit{})) == C.Vacant{} <> pick(on, a, b) : C.Board}:
  match on:
    case True{}: {==}
    case False{}: {==}

def sub_zero(+n: Nat) -> {Nat.sub(n, 0n) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def blank_set(+n: Nat, +i: Nat, +c: C.Cell, +t: C.Board) -> {skip_set(n, i, c, t) == List.set(&2, C.Cell, blanks(n, t), i, c) : C.Board}:
  match n i:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n++d 0n: Equal.cong(Nat, C.Board, v => c <> blanks(v, t), Nat.sub(d, 0n), d, sub_zero(d))
    case 1n++d 1n++j:
      %Equal.sym(C.Board, skip_set(1n+d, 1n+j, c, t), C.Vacant{} <> skip_set(d, j, c, t),
        shift_pick(Nat.is_lt(j, d), u => blanks(j, c <> blanks(Nat.sub(d, 1n+j), t)), u => blanks(d, List.set(&2, C.Cell, t, Nat.sub(j, d), c)))) :
        {_ == C.Vacant{} <> List.set(&2, C.Cell, blanks(d, t), j, c) : C.Board}
      Equal.cong(C.Board, C.Board, b => C.Vacant{} <> b, skip_set(d, j, c, t), List.set(&2, C.Cell, blanks(d, t), j, c), blank_set(d, j, c, t))

def put_run(+on: Bool, +n: Nat, +j: Nat, +c: C.Cell, +t: Board, rest: Unit -> Board,
    eq: {expand(rest(Unit{})) == List.set(&2, C.Cell, expand(t), Nat.sub(j, n), c) : C.Board}) ->
    {expand(choose(on, u => pad(j, cell(c, pad(Nat.sub(n, 1n+j), t))), u => pad(n, rest(Unit{})))) ==
     pick(on, u => blanks(j, c <> blanks(Nat.sub(n, 1n+j), expand(t))), u => blanks(n, List.set(&2, C.Cell, expand(t), Nat.sub(j, n), c))) : C.Board}:
  match on:
    case True{}:
      +d = Nat.sub(n, 1n+j)
      +r = pad(d, t)
      %Equal.sym(C.Board, expand(pad(j, cell(c, r))), blanks(j, expand(cell(c, r))), padded(j, cell(c, r))) :
        {_ == blanks(j, c <> blanks(d, expand(t))) : C.Board}
      %Equal.sym(C.Board, expand(cell(c, r)), c <> expand(r), placed(c, r)) :
        {blanks(j, _) == blanks(j, c <> blanks(d, expand(t))) : C.Board}
      Equal.cong(C.Board, C.Board, b => blanks(j, c <> b), expand(r), blanks(d, expand(t)), padded(d, t))
    case False{}:
      %Equal.sym(C.Board, expand(pad(n, rest(Unit{}))), blanks(n, expand(rest(Unit{}))), padded(n, rest(Unit{}))) :
        {_ == blanks(n, List.set(&2, C.Cell, expand(t), Nat.sub(j, n), c)) : C.Board}
      Equal.cong(C.Board, C.Board, b => blanks(n, b), expand(rest(Unit{})), List.set(&2, C.Cell, expand(t), Nat.sub(j, n), c), eq)

def write_exact(+t: Board, +i: Nat, +c: C.Cell) -> {expand(write(t, i, c)) == List.set(&2, C.Cell, expand(t), i, c) : C.Board}:
  match t i:
    case End{} _: {==}
    case Occupied{_, _, +r} 0n: placed(c, r)
    case Occupied{+w, +k, +r} 1n++j:
      Equal.cong(C.Board, C.Board, b => C.Man{w, k} <> b, expand(write(r, j, c)), List.set(&2, C.Cell, expand(r), j, c), write_exact(r, j, c))
    case EmptyRun{+n, +r} +j:
      +off = Nat.sub(j, n)
      Equal.trans(C.Board, expand(write(t, j, c)), skip_set(n, j, c, expand(r)), List.set(&2, C.Cell, expand(t), j, c),
        put_run(Nat.is_lt(j, n), n, j, c, r, u => write(r, off, c), write_exact(r, off, c)), blank_set(n, j, c, expand(r)))

def put_exact(+t: Board, +s: U32, +c: C.Cell) -> {expand(put(t, s, c)) == C.put(expand(t), s, c) : C.Board}: write_exact(t, U32.to_nat(s), c)

def scan(t: Board, n: Nat, +s: U32, acc: S.Men) -> S.Men:
  match t n:
    case _ 0n: acc
    case End{} _: acc
    case Occupied{w, k, r} 1n+j: scan(r, j, U32.inc(s), S.Man{s, w, k} <> acc)
    case EmptyRun{+d, r} +j: scan(r, Nat.sub(j, d), S.offset(Nat.min(j, d), s), acc)

def men(t: Board) -> S.Men: scan(t, 64n, 0, [])

def empty_scan(+d: Nat, +n: Nat, +s: U32, +r: C.Board, +acc: S.Men) ->
    {S.collect(Nat.sub(n, d), S.offset(Nat.min(n, d), s), r, acc) == S.collect(n, s, blanks(d, r), acc) : S.Men}:
  match d n:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n++i 1n++j: empty_scan(i, j, U32.inc(s), r, acc)

def scanned(+t: Board, +n: Nat, +s: U32, +acc: S.Men) -> {scan(t, n, s, acc) == S.collect(n, s, expand(t), acc) : S.Men}:
  match t n:
    case _ 0n: {==}
    case End{} 1n+_: {==}
    case Occupied{+w, +k, +r} 1n++j: scanned(r, j, U32.inc(s), S.Man{s, w, k} <> acc)
    case EmptyRun{+d, +r} 1n++j:
      +n = {1n+j : Nat}
      +len = Nat.sub(n, d)
      +next = S.offset(Nat.min(n, d), s)
      Equal.trans(S.Men, scan(r, len, next, acc), S.collect(len, next, expand(r), acc), S.collect(n, s, expand(t), acc),
        scanned(r, len, next, acc), empty_scan(d, n, s, expand(r), acc))
