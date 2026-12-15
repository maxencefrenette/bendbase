import Base
import ../laws/move_rules.bend as C
import ./occupied_squares.bend as S

# Store each piece together with the number of empty squares before it.
# The final gap preserves the length even for boards shorter than 64.
type Board is Data:
  End{gap: Nat}
  Occupied{gap: Nat, white: Bool, kind: C.KindOfMan, tail: Board}

def gap(t: Board) -> Nat:
  match t:
    case End{n}: n
    case Occupied{n, _, _, _}: n

def blanks(n: Nat, tail: C.Board) -> C.Board:
  match n:
    case 0n: tail
    case 1n+d: C.Vacant{} <> blanks(d, tail)

def expand(t: Board) -> C.Board:
  match t:
    case End{n}: blanks(n, [])
    case Occupied{n, w, k, rest}: blanks(n, C.Man{w, k} <> expand(rest))

# When a sparse lookup misses we still need a full child position. Keep
# this conversion tail recursive so the move loop can stay in one task.
def blanks_rev(n: Nat, acc: C.Board) -> C.Board:
  match n:
    case 0n: acc
    case 1n+d: blanks_rev(d, C.Vacant{} <> acc)

def backwards(t: Board, acc: C.Board) -> C.Board:
  match t:
    case End{n}: blanks_rev(n, acc)
    case Occupied{n, w, k, rest}: backwards(rest, C.Man{w, k} <> blanks_rev(n, acc))

def materialize(t: Board) -> C.Board: List.reverse(&2, C.Cell, backwards(t, []))

def restore(+n: Nat, +acc: C.Board, +t: C.Board) ->
    {List.reverse.go(&2, C.Cell, blanks_rev(n, acc), t) == List.reverse.go(&2, C.Cell, acc, blanks(n, t)) : C.Board}:
  match n:
    case 0n: {==}
    case 1n++i: restore(i, C.Vacant{} <> acc, t)

def restored(+t: Board, +acc: C.Board) ->
    {List.reverse(&2, C.Cell, backwards(t, acc)) == List.reverse.go(&2, C.Cell, acc, expand(t)) : C.Board}:
  match t:
    case End{+n}: restore(n, acc, [])
    case Occupied{+n, +w, +k, +rest}:
      +v = {C.Man{w, k} <> blanks_rev(n, acc) : C.Board}
      Equal.trans(C.Board, List.reverse(&2, C.Cell, backwards(rest, v)), List.reverse.go(&2, C.Cell, v, expand(rest)),
        List.reverse.go(&2, C.Cell, acc, expand(t)), restored(rest, v), restore(n, acc, C.Man{w, k} <> expand(rest)))

def materialized(+t: Board) -> {materialize(t) == expand(t) : C.Board}: restored(t, [])

def pad(n: Nat, t: Board) -> Board:
  match t:
    case End{d}: End{Nat.add(n, d)}
    case Occupied{d, w, k, rest}: Occupied{Nat.add(n, d), w, k, rest}

def place(n: Nat, c: C.Cell, t: Board) -> Board:
  match c:
    case C.Vacant{}: pad(1n+n, t)
    case C.Man{w, k}: Occupied{n, w, k, t}

def above(+n: Nat, +d: Nat, +t: C.Board) -> {blanks(Nat.add(n, d), t) == blanks(n, blanks(d, t)) : C.Board}:
  match n:
    case 0n: {==}
    case 1n++j: Equal.cong(C.Board, C.Board, b => C.Vacant{} <> b, blanks(Nat.add(j, d), t), blanks(j, blanks(d, t)), above(j, d, t))

def padded(+n: Nat, +t: Board) -> {expand(pad(n, t)) == blanks(n, expand(t)) : C.Board}:
  match t:
    case End{+d}: above(n, d, [])
    case Occupied{+d, +w, +k, +rest}: above(n, d, C.Man{w, k} <> expand(rest))

def shift(+n: Nat, +b: C.Board) ->
    {blanks(1n+n, b) == blanks(n, C.Vacant{} <> b) : C.Board}:
  match n:
    case 0n: {==}
    case 1n++j: Equal.cong(C.Board, C.Board, v => C.Vacant{} <> v, blanks(1n+j, b), blanks(j, C.Vacant{} <> b), shift(j, b))

def placed(+n: Nat, +c: C.Cell, +t: Board) -> {expand(place(n, c, t)) == blanks(n, c <> expand(t)) : C.Board}:
  match c:
    case C.Vacant{}:
      Equal.trans(C.Board, expand(pad(1n+n, t)), blanks(1n+n, expand(t)), blanks(n, c <> expand(t)), padded(1n+n, t), shift(n, expand(t)))
    case C.Man{_, _}: {==}

def seek(t: Board, before: Bool, i: Nat) -> C.Cell:
  match t before i:
    case End{_} _ _: C.Vacant{}
    case Occupied{_, _, _, _} True{} _: C.Vacant{}
    case Occupied{_, w, k, _} False{} 0n: C.Man{w, k}
    case Occupied{_, _, _, +r} False{} 1n++j:
      +d = gap(r)
      seek(r, Nat.is_lt(j, d), Nat.sub(j, d))

def get(+t: Board, +i: Nat) -> C.Cell:
  +d = gap(t)
  seek(t, Nat.is_lt(i, d), Nat.sub(i, d))

def at(t: Board, i: U32) -> C.Cell: get(t, U32.to_nat(i))

def read_end(+n: Nat, +i: Nat) ->
    {C.Vacant{} == C.get_cell(List.get(&2, C.Cell, blanks(n, []), i)) : C.Cell}:
  match n i:
    case 0n _: {==}
    case 1n+_ 0n: {==}
    case 1n++d 1n++j: read_end(d, j)

def read_man(+n: Nat, +i: Nat, +w: Bool, +k: C.KindOfMan, +r: Board, +len: Nat,
    rest: @+j:Nat -> {get(r, j) == C.get_cell(List.get(&2, C.Cell, expand(r), j)) : C.Cell}) ->
    {seek(Occupied{len, w, k, r}, Nat.is_lt(i, n), Nat.sub(i, n)) == C.get_cell(List.get(&2, C.Cell, blanks(n, C.Man{w, k} <> expand(r)), i)) : C.Cell}:
  match n i:
    case 0n 0n: {==}
    case 0n 1n++j: rest(j)
    case 1n+_ 0n: {==}
    case 1n++d 1n++j: read_man(d, j, w, k, r, len, rest)

def read_exact(+t: Board, +i: Nat) -> {get(t, i) == C.get_cell(List.get(&2, C.Cell, expand(t), i)) : C.Cell}:
  match t:
    case End{+n}: read_end(n, i)
    case Occupied{+n, +w, +k, +r}: read_man(n, i, w, k, r, n, +j => read_exact(r, j))

def at_exact(+t: Board, +s: U32) -> {at(t, s) == C.at(expand(t), s) : C.Cell}: read_exact(t, U32.to_nat(s))

# Copy only the prefix of a changed square. Everything after it stays shared.
def rebuild(path: Board, t: Board) -> Board:
  match path:
    case End{_}: t
    case Occupied{n, w, k, prev}: rebuild(prev, Occupied{n, w, k, t})

def prefix(path: Board, t: C.Board) -> C.Board:
  match path:
    case End{_}: t
    case Occupied{n, w, k, prev}: prefix(prev, blanks(n, C.Man{w, k} <> t))

def rebuilt(+path: Board, +t: Board) -> {expand(rebuild(path, t)) == prefix(path, expand(t)) : C.Board}:
  match path:
    case End{_}: {==}
    case Occupied{+n, +w, +k, +prev}: rebuilt(prev, Occupied{n, w, k, t})

def update(t: Board, before: Bool, off: Nat, +i: Nat, c: C.Cell, path: Board) -> Board:
  match t before off:
    case End{n} True{} _: rebuild(path, place(i, c, End{Nat.sub(n, 1n+i)}))
    case End{n} False{} _: rebuild(path, End{n})
    case Occupied{n, w, k, r} True{} _: rebuild(path, place(i, c, Occupied{Nat.sub(n, 1n+i), w, k, r}))
    case Occupied{n, _, _, r} False{} 0n: rebuild(path, place(n, c, r))
    case Occupied{n, w, k, +r} False{} 1n++j:
      +d = gap(r)
      update(r, Nat.is_lt(j, d), Nat.sub(j, d), j, c, Occupied{n, w, k, path})

def write(+t: Board, +i: Nat, c: C.Cell, path: Board) -> Board:
  +d = gap(t)
  update(t, Nat.is_lt(i, d), Nat.sub(i, d), i, c, path)

# Keep the first four pending pieces in locals. An arbitrary suffix
# still uses the general tail-recursive writer.
def change(~more: Board -> Nat -> C.Cell -> Board, t: Board, before: Bool, off: Nat, +i: Nat, c: C.Cell) -> Board:
  match t before off:
    case End{n} True{} _: place(i, c, End{Nat.sub(n, 1n+i)})
    case End{n} False{} _: End{n}
    case Occupied{n, w, k, r} True{} _: place(i, c, Occupied{Nat.sub(n, 1n+i), w, k, r})
    case Occupied{n, _, _, r} False{} 0n: place(n, c, r)
    case Occupied{n, w, k, r} False{} 1n+j: Occupied{n, w, k, more(r, j, c)}

def change_one(~more: Board -> Nat -> C.Cell -> Board, +t: Board, +i: Nat, c: C.Cell) -> Board:
  +d = gap(t)
  change(~more, t, Nat.is_lt(i, d), Nat.sub(i, d), i, c)

def rest(t: Board, i: Nat, c: C.Cell) -> Board: write(t, i, c, End{0n})

def one(t: Board, i: Nat, c: C.Cell) -> Board: change_one(~rest, t, i, c)
def two(t: Board, i: Nat, c: C.Cell) -> Board: change_one(~one, t, i, c)
def three(t: Board, i: Nat, c: C.Cell) -> Board: change_one(~two, t, i, c)
def put(t: Board, i: U32, c: C.Cell) -> Board: change_one(~three, t, U32.to_nat(i), c)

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

def replaced(+path: Board, +n: Nat, +c: C.Cell, +t: Board) ->
    {expand(rebuild(path, place(n, c, t))) == prefix(path, blanks(n, c <> expand(t))) : C.Board}:
  %placed(n, c, t) : {expand(rebuild(path, place(n, c, t))) == prefix(path, _) : C.Board}
  rebuilt(path, place(n, c, t))

def write_end(+n: Nat, +i: Nat, +c: C.Cell, +path: Board, +before: Bool, +off: Nat) ->
    {expand(update(End{n}, before, off, i, c, path)) ==
     prefix(path, pick(before, u => blanks(i, c <> blanks(Nat.sub(n, 1n+i), [])), u => blanks(n, List.set(&2, C.Cell, [], off, c)))) : C.Board}:
  match before:
    case True{}: replaced(path, i, c, End{Nat.sub(n, 1n+i)})
    case False{}: rebuilt(path, End{n})

def write_man(+n: Nat, +i: Nat, +w: Bool, +k: C.KindOfMan, +r: Board, +c: C.Cell, +path: Board, +before: Bool, +off: Nat,
    rest: @+j:Nat -> {expand(write(r, j, c, Occupied{n, w, k, path})) == prefix(Occupied{n, w, k, path}, List.set(&2, C.Cell, expand(r), j, c)) : C.Board}) ->
    {expand(update(Occupied{n, w, k, r}, before, off, i, c, path)) ==
     prefix(path, pick(before, u => blanks(i, c <> blanks(Nat.sub(n, 1n+i), C.Man{w, k} <> expand(r))),
       u => blanks(n, List.set(&2, C.Cell, C.Man{w, k} <> expand(r), off, c)))) : C.Board}:
  match before off:
    case True{} _: replaced(path, i, c, Occupied{Nat.sub(n, 1n+i), w, k, r})
    case False{} 0n: replaced(path, n, c, r)
    case False{} 1n++j: rest(j)

def write_exact(+t: Board, +i: Nat, +c: C.Cell, +path: Board) ->
    {expand(write(t, i, c, path)) == prefix(path, List.set(&2, C.Cell, expand(t), i, c)) : C.Board}:
  match t:
    case End{+n}:
      %blank_set(n, i, c, []) : {expand(write(t, i, c, path)) == prefix(path, _) : C.Board}
      write_end(n, i, c, path, Nat.is_lt(i, n), Nat.sub(i, n))
    case Occupied{+n, +w, +k, +r}:
      %blank_set(n, i, c, C.Man{w, k} <> expand(r)) : {expand(write(t, i, c, path)) == prefix(path, _) : C.Board}
      write_man(n, i, w, k, r, c, path, Nat.is_lt(i, n), Nat.sub(i, n), +j => write_exact(r, j, c, Occupied{n, w, k, path}))

def changed_end(~more: Board -> Nat -> C.Cell -> Board, +n: Nat, +i: Nat, +c: C.Cell, +before: Bool, +off: Nat) ->
    {expand(change(~more, End{n}, before, off, i, c)) ==
     pick(before, u => blanks(i, c <> blanks(Nat.sub(n, 1n+i), [])), u => blanks(n, List.set(&2, C.Cell, [], off, c))) : C.Board}:
  match before:
    case True{}: placed(i, c, End{Nat.sub(n, 1n+i)})
    case False{}: {==}

def changed_man(~more: Board -> Nat -> C.Cell -> Board, +n: Nat, +i: Nat, +w: Bool, +k: C.KindOfMan, +r: Board, +c: C.Cell, +before: Bool, +off: Nat,
    ok: @+j:Nat -> {expand(more(r, j, c)) == List.set(&2, C.Cell, expand(r), j, c) : C.Board}) ->
    {expand(change(~more, Occupied{n, w, k, r}, before, off, i, c)) ==
     pick(before, u => blanks(i, c <> blanks(Nat.sub(n, 1n+i), C.Man{w, k} <> expand(r))),
       u => blanks(n, List.set(&2, C.Cell, C.Man{w, k} <> expand(r), off, c))) : C.Board}:
  match before off:
    case True{} _: placed(i, c, Occupied{Nat.sub(n, 1n+i), w, k, r})
    case False{} 0n: placed(n, c, r)
    case False{} 1n++j: Equal.cong(C.Board, C.Board, v => blanks(n, C.Man{w, k} <> v),
      expand(more(r, j, c)), List.set(&2, C.Cell, expand(r), j, c), ok(j))

def changed(~more: Board -> Nat -> C.Cell -> Board, +t: Board, +i: Nat, +c: C.Cell,
    ok: @+r:Board -> @+j:Nat -> {expand(more(r, j, c)) == List.set(&2, C.Cell, expand(r), j, c) : C.Board}) ->
    {expand(change_one(~more, t, i, c)) == List.set(&2, C.Cell, expand(t), i, c) : C.Board}:
  match t:
    case End{+n}:
      %blank_set(n, i, c, []) : {expand(change_one(~more, t, i, c)) == _ : C.Board}
      changed_end(~more, n, i, c, Nat.is_lt(i, n), Nat.sub(i, n))
    case Occupied{+n, +w, +k, +r}:
      %blank_set(n, i, c, C.Man{w, k} <> expand(r)) : {expand(change_one(~more, t, i, c)) == _ : C.Board}
      changed_man(~more, n, i, w, k, r, c, Nat.is_lt(i, n), Nat.sub(i, n), ok(r))

def put_exact(+t: Board, +s: U32, +c: C.Cell) -> {expand(put(t, s, c)) == C.put(expand(t), s, c) : C.Board}:
  changed(~three, t, U32.to_nat(s), c, +u => +i =>
    changed(~two, u, i, c, +v => +j =>
      changed(~one, v, j, c, +a => +n =>
        changed(~rest, a, n, c, +b => +m => write_exact(b, m, c, End{0n})))))

def collect(t: Board, n: Nat, +s: U32, acc: S.Men) -> S.Men:
  match t n:
    case End{_} _: acc
    case Occupied{_, _, _, _} 0n: acc
    case Occupied{_, w, k, +r} 1n++j:
      +d = gap(r)
      collect(r, Nat.sub(j, d), S.offset(Nat.min(j, d), U32.inc(s)), S.Man{s, w, k} <> acc)

def scan(+t: Board, +n: Nat, s: U32, acc: S.Men) -> S.Men:
  +d = gap(t)
  collect(t, Nat.sub(n, d), S.offset(Nat.min(n, d), s), acc)

def men(t: Board) -> S.Men: scan(t, 64n, 0, [])

def empty_scan(+d: Nat, +n: Nat, +s: U32, +r: C.Board, +acc: S.Men) ->
    {S.collect(Nat.sub(n, d), S.offset(Nat.min(n, d), s), r, acc) == S.collect(n, s, blanks(d, r), acc) : S.Men}:
  match d n:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n++i 1n++j: empty_scan(i, j, U32.inc(s), r, acc)

def collected_end(+d: Nat, +n: Nat, +s: U32, +acc: S.Men) ->
    {collect(End{d}, n, s, acc) == S.collect(n, s, [], acc) : S.Men}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def collected_man(+d: Nat, +w: Bool, +k: C.KindOfMan, +r: Board, +n: Nat, +s: U32, +acc: S.Men,
    rest: @+j:Nat -> {scan(r, j, U32.inc(s), S.Man{s, w, k} <> acc) == S.collect(j, U32.inc(s), expand(r), S.Man{s, w, k} <> acc) : S.Men}) ->
    {collect(Occupied{d, w, k, r}, n, s, acc) == S.collect(n, s, C.Man{w, k} <> expand(r), acc) : S.Men}:
  match n:
    case 0n: {==}
    case 1n++j: rest(j)

def scanned(+t: Board, +n: Nat, +s: U32, +acc: S.Men) -> {scan(t, n, s, acc) == S.collect(n, s, expand(t), acc) : S.Men}:
  match t:
    case End{+d}:
      %empty_scan(d, n, s, [], acc) : {scan(t, n, s, acc) == _ : S.Men}
      collected_end(d, Nat.sub(n, d), S.offset(Nat.min(n, d), s), acc)
    case Occupied{+d, +w, +k, +r}:
      +next = S.offset(Nat.min(n, d), s)
      %empty_scan(d, n, s, C.Man{w, k} <> expand(r), acc) : {scan(t, n, s, acc) == _ : S.Men}
      collected_man(d, w, k, r, Nat.sub(n, d), next, acc, +j => scanned(r, j, U32.inc(next), S.Man{next, w, k} <> acc))
