import Base
import ./bit_laws.bend as Bits
import ../laws/move_rules.bend as C
import ./kvk_move.bend as Move
import ./king_safety.bend as K
import ./square_range.bend as Range
import ./occupied_squares.bend as S
import ./sparse_board.bend as B
import ./board_safety.bend as Safety

# If a ray has no overlap with a union of squares it has no overlap
# with either part. Prove that fact once on the bits in a machine word.
def head(-n: Nat, w: Word(1n+n)) -> Bool:
  match w:
    case WCon{b, _}: b

def tail(-n: Nat, w: Word(1n+n)) -> Word(n):
  match w:
    case WCon{_, t}: t

def split_bit(+m: Bool, +x: Bool, +y: Bool, +ok: {m && (x || y) == False{} : Bool}) ->
    {m && x == False{} : Bool} & {m && y == False{} : Bool}:
  match m:
    case False{}: ({==}, {==})
    case True{}: (K.or_left(x, y, ok), K.or_right(x, y, ok))

def blank(+n: Nat, +b: Bool, +w: Word(n), clear: {b == False{} : Bool}, rest: {w == Word.zero(n) : Word(n)}) ->
    {WCon{b, w} == Word.zero(1n+n) : Word(1n+n)}:
  %clear : {WCon{b, w} == WCon{_, Word.zero(n)} : Word(1n+n)}
  %rest : {WCon{b, w} == WCon{b, _} : Word(1n+n)}
  {==}

def combined(+n: Nat, +a: Bool, +b: Bool, +x: Word(n), +y: Word(n),
             heads: {a == False{} : Bool} & {b == False{} : Bool}, tails: {x == Word.zero(n) : Word(n)} & {y == Word.zero(n) : Word(n)}) ->
    {WCon{a, x} == Word.zero(1n+n) : Word(1n+n)} & {WCon{b, y} == Word.zero(1n+n) : Word(1n+n)}:
  (l, r) = heads
  (s, t) = tails
  (blank(n, a, x, l, s), blank(n, b, y, r, t))

def split(+n: Nat, +m: Word(n), +x: Word(n), +y: Word(n),
          +ok: {Word.and(n, m, Word.or(n, x, y)) == Word.zero(n) : Word(n)}) ->
    {Word.and(n, m, x) == Word.zero(n) : Word(n)} & {Word.and(n, m, y) == Word.zero(n) : Word(n)}:
  match n:
    case 0n: ({==}, {==})
    case 1n++j:
      match m x y:
        case WCon{+a, +p} WCon{+b, +q} WCon{+c, +r}:
          +v = Word.and(n, m, Word.or(n, x, y))
          +z = Word.zero(n)
          combined(j, a && b, a && c, Word.and(j, p, q), Word.and(j, p, r),
            split_bit(a, b, c, Equal.cong(Word(n), Bool, u => head(j, u), v, z, ok)),
            split(j, p, q, r, Equal.cong(Word(n), Word(j), u => tail(j, u), v, z, ok)))

def bits(x: U32) -> Word(32n):
  match x:
    case U32{w}: w

def zero(+x: U32, ok: {x == 0 : U32}) -> {U32.is_eq(x, 0) == True{} : Bool}:
  %Equal.sym(U32, x, 0, ok) : {U32.is_eq(_, 0) == True{} : Bool}
  {==}

def miss(mask: U32, x: U32) -> Bool: U32.is_eq(U32.and(mask, x), 0)

def zeros(+x: Word(32n), +y: Word(32n), pair: {x == Word.zero(32n) : Word(32n)} & {y == Word.zero(32n) : Word(32n)}) ->
    {U32.is_eq(U32{x}, 0) == True{} : Bool} & {U32.is_eq(U32{y}, 0) == True{} : Bool}:
  (l, r) = pair
  (zero(U32{x}, Equal.cong(Word(32n), U32, u => U32{u}, x, Word.zero(32n), l)),
   zero(U32{y}, Equal.cong(Word(32n), U32, u => U32{u}, y, Word.zero(32n), r)))

def separate(+m: U32, +x: U32, +y: U32, ok: {miss(m, U32.or(x, y)) == True{} : Bool}) ->
    {miss(m, x) == True{} : Bool} & {miss(m, y) == True{} : Bool}:
  match m x y:
    case U32{+a} U32{+b} U32{+c}:
      +v = U32.and(m, U32.or(x, y))
      zeros(Word.and(32n, a, b), Word.and(32n, a, c),
        split(32n, a, b, c, Equal.cong(U32, Word(32n), u => bits(u), v, 0, Move.eq_u32(v, 0, ok))))

type Mask is Data:
  Mask{lo: U32, hi: U32}

def empty() -> Mask: Mask{0, 0}

def bit_at(low: Bool, bit: U32) -> Mask:
  match low:
    case True{}: Mask{bit, 0}
    case False{}: Mask{0, bit}

def square(+s: U32) -> Mask:
  +bit = U32.shln(1, U32.to_nat(U32.and(s, 31)))
  bit_at(U32.is_lt(s, 32), bit)

def union(x: Mask, y: Mask) -> Mask:
  match x y:
    case Mask{a, b} Mask{c, d}: Mask{U32.or(a, c), U32.or(b, d)}

def disjoint(mask: Mask, cells: Mask) -> Bool:
  match mask cells:
    case Mask{a, b} Mask{c, d}: miss(a, c) && miss(b, d)

def zip(+a: Bool, +b: Bool, +c: Bool, +d: Bool,
        low: {a == True{} : Bool} & {b == True{} : Bool}, high: {c == True{} : Bool} & {d == True{} : Bool}) ->
    {a && c == True{} : Bool} & {b && d == True{} : Bool}:
  (p, q) = low
  (r, s) = high
  (Range.holds(a, c, p, r), Range.holds(b, d, q, s))

def apart(+m: Mask, +x: Mask, +y: Mask, +ok: {disjoint(m, union(x, y)) == True{} : Bool}) ->
    {disjoint(m, x) == True{} : Bool} & {disjoint(m, y) == True{} : Bool}:
  match m x y:
    case Mask{+a, +b} Mask{+l, +h} Mask{+p, +q}:
      +lo = miss(a, U32.or(l, p))
      +hi = miss(b, U32.or(h, q))
      zip(miss(a, l), miss(a, p), miss(b, h), miss(b, q), separate(a, l, p, K.and_left(lo, hi, ok)), separate(b, h, q, K.and_right(lo, hi, ok)))

# A disjoint ray can also be reconstructed from two disjoint parts.
def distribute(+a: Bool, +b: Bool, +c: Bool) ->
    {a && (b || c) == (a && b) || (a && c) : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def distributed(+n: Nat, +m: Word(n), +x: Word(n), +y: Word(n)) ->
    {Word.and(n,m,Word.or(n,x,y)) == Word.or(n,Word.and(n,m,x),Word.and(n,m,y)) : Word(n)}:
  match n:
    case 0n: {==}
    case 1n++j:
      match m x y:
        case WCon{+a,+p} WCon{+b,+q} WCon{+c,+r}:
          +v = Word.and(j,p,Word.or(j,q,r))
          +u = Word.or(j,Word.and(j,p,q),Word.and(j,p,r))
          %distribute(a,b,c) : {WCon{a && (b || c),v} == WCon{_,u} : Word(n)}
          Equal.cong(Word(j),Word(n),w => WCon{a && (b || c),w},v,u,distributed(j,p,q,r))

def merged(+m: U32, +x: U32, +y: U32) ->
    {U32.and(m,U32.or(x,y)) == U32.or(U32.and(m,x),U32.and(m,y)) : U32}:
  match m x y:
    case U32{+a} U32{+b} U32{+c}:
      Equal.cong(Word(32n),U32,w => U32{w},Word.and(32n,a,Word.or(32n,b,c)),
        Word.or(32n,Word.and(32n,a,b),Word.and(32n,a,c)),distributed(32n,a,b,c))

def misses(+m: U32, +x: U32, +y: U32, l: {miss(m,x) == True{} : Bool}, r: {miss(m,y) == True{} : Bool}) ->
    {miss(m,U32.or(x,y)) == True{} : Bool}:
  +p = U32.and(m,x)
  +q = U32.and(m,y)
  %Equal.sym(U32,U32.and(m,U32.or(x,y)),U32.or(p,q),merged(m,x,y)) :
    {U32.is_eq(_,0) == True{} : Bool}
  %Equal.sym(U32,p,0,Move.eq_u32(p,0,l)) : {U32.is_eq(U32.or(_,q),0) == True{} : Bool}
  %Equal.sym(U32,q,0,Move.eq_u32(q,0,r)) : {U32.is_eq(U32.or(0,_),0) == True{} : Bool}
  {==}

def joined(+m: Mask, +x: Mask, +y: Mask, +l: {disjoint(m,x) == True{} : Bool}, +r: {disjoint(m,y) == True{} : Bool}) ->
    {disjoint(m,union(x,y)) == True{} : Bool}:
  match m x y:
    case Mask{+a,+b} Mask{+i,+j} Mask{+u,+v}:
      +p = miss(a,i)
      +q = miss(b,j)
      +s = miss(a,u)
      +t = miss(b,v)
      Range.holds(miss(a,U32.or(i,u)),miss(b,U32.or(j,v)),
        misses(a,i,u,K.and_left(p,q,l),K.and_left(s,t,r)),misses(b,j,v,K.and_right(p,q,l),K.and_right(s,t,r)))

def together(+x: Bool, +y: Bool, pair: {x == True{} : Bool} & {y == True{} : Bool}) -> {x && y == True{} : Bool}:
  (l,r) = pair
  Range.holds(x,y,l,r)

def same(+a: Bool, +b: Bool, +c: Bool,
    f: {a == True{} : Bool} -> ({b == True{} : Bool} & {c == True{} : Bool}),
    g: {b == True{} : Bool} -> {c == True{} : Bool} -> {a == True{} : Bool}) ->
    {a == b && c : Bool}:
  match a b c:
    case False{} False{} _: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: g({==},{==})
    case True{} +x +y:
      Equal.sym(Bool,x && y,True{},together(x,y,f({==})))

def separate_all(+m: Mask, +x: Mask, +y: Mask) ->
    {disjoint(m,union(x,y)) == disjoint(m,x) && disjoint(m,y) : Bool}:
  same(disjoint(m,union(x,y)),disjoint(m,x),disjoint(m,y),ok => apart(m,x,y,ok),l => r => joined(m,x,y,l,r))

def empty_part(+m: Mask) -> {disjoint(m,empty()) == True{} : Bool}:
  match m:
    case Mask{U32{+x},U32{+y}}:
      Range.holds(miss(U32{x},0),miss(U32{y},0),
        zero(U32.and(U32{x},0),Equal.cong(Word(32n),U32,w => U32{w},Word.and(32n,x,Word.zero(32n)),Word.zero(32n),Bits.masked_out(32n,x))),
        zero(U32.and(U32{y},0),Equal.cong(Word(32n),U32,w => U32{w},Word.and(32n,y,Word.zero(32n)),Word.zero(32n),Bits.masked_out(32n,y))))

type Occupancy is Data:
  Cells{mask: Mask, valid: Bool}

def none() -> Occupancy: Cells{empty(), True{}}

def mark(+s: U32, o: Occupancy) -> Occupancy:
  match o:
    case Cells{m, valid}: Cells{union(square(s), m), U32.is_lt(s, 64) && valid}

def collect(xs: S.Men) -> Occupancy:
  match xs:
    case Nil{}: none()
    case S.Man{s, _, _} <> t: mark(s, collect(t))

def place(u: Unit, s: U32, w: Bool, k: C.KindOfMan, o: Occupancy) -> Occupancy:
  mark(s,o)

def scan(t: B.Board, n: Nat, +s: U32, acc: Occupancy) -> Occupancy:
  Safety.walk(~Unit,~Occupancy,~place,Unit{},t,n,s,acc)

def occupied(+t: B.Board) -> Occupancy:
  +d = B.gap(t)
  scan(t, Nat.sub(64n, d), S.offset(Nat.min(64n, d), 0), none())

def scanned(+t: B.Board, +n: Nat, +s: U32, +xs: S.Men) ->
    {scan(t, n, s, collect(xs)) == collect(B.collect(t, n, s, xs)) : Occupancy}:
  match t n:
    case B.End{_} _: {==}
    case B.Occupied{_, _, _, _} 0n: {==}
    case B.Occupied{_, +w, +k, +r} 1n++j:
      +d = B.gap(r)
      scanned(r, Nat.sub(j, d), S.offset(Nat.min(j, d), U32.inc(s)), S.Man{s, w, k} <> xs)

def collected(+t: B.Board) -> {occupied(t) == collect(B.men(t)) : Occupancy}:
  +d = B.gap(t)
  scanned(t, Nat.sub(64n, d), S.offset(Nat.min(64n, d), 0), [])

def clear(mask: Mask, o: Occupancy) -> Bool:
  match o:
    case Cells{m, valid}: valid && disjoint(mask, m)

def partial(+p: Bool, +q: Bool, +v: Bool, ok: {v == True{} : Bool}, a: {p == True{} : Bool} & {q == True{} : Bool}) ->
    {p == True{} : Bool} & {v && q == True{} : Bool}:
  (l, r) = a
  (l, Range.holds(v, q, ok, r))

def parts(+m: Mask, +s: U32, +o: Occupancy, +ok: {clear(m, mark(s, o)) == True{} : Bool}) ->
    Range.inside(s) & ({disjoint(m, square(s)) == True{} : Bool} & {clear(m, o) == True{} : Bool}):
  match o:
    case Cells{+x, +v}:
      +on = U32.is_lt(s, 64)
      +free = disjoint(m, union(square(s), x))
      +valid = K.and_left(on && v, free, ok)
      (K.and_left(on, v, valid), partial(disjoint(m, square(s)), disjoint(m, x), v, K.and_right(on, v, valid),
        apart(m, square(s), x, K.and_right(on && v, free, ok))))

# The mask must contain exactly the squares between the endpoints.
# This certifies blocked rays as well as clear ones.
type Segment is Data:
  Segment{a: U32, b: U32, bits: Mask}

def covers(+v: Segment, +s: U32) -> Bool:
  match v:
    case Segment{a, b, m}: Bool.xor(C.between(a,b,s),disjoint(m,square(s)))

def audit(n: Nat, +v: Segment, acc: Bool) -> Bool:
  match n:
    case 0n: acc
    case 1n++j: audit(j, v, covers(v, U32.from_nat(j)) && acc)

def started(+n: Nat, +v: Segment, +acc: Bool, ok: {audit(n, v, acc) == True{} : Bool}) -> {acc == True{} : Bool}:
  match n:
    case 0n: ok
    case 1n++j:
      +x = covers(v, U32.from_nat(j))
      K.and_right(x, acc, started(j, v, x && acc, ok))

def accepted(+n: Nat, +v: Segment, +acc: Bool, +ok: {audit(n, v, acc) == True{} : Bool}) ->
    {Range.every(~Segment, ~covers, n, v) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n++j:
      +x = covers(v, U32.from_nat(j))
      Range.holds(x, Range.every(~Segment, ~covers, j, v), K.and_left(x, acc, started(j, v, x && acc, ok)), accepted(j, v, x && acc, ok))

def valid(n: Nat, a: U32, b: U32, m: Mask) -> Bool:
  audit(n, Segment{a, b, m}, True{})

def add(yes: Bool, s: U32, acc: Mask) -> Mask:
  match yes:
    case True{}: union(square(s), acc)
    case False{}: acc

def along(n: Nat, +a: U32, +b: U32, acc: Mask) -> Mask:
  match n:
    case 0n: acc
    case 1n++j:
      +s = U32.from_nat(j)
      along(j, a, b, add(C.between(a, b, s), s, acc))

def hint(+n: Nat, +a: U32, +b: U32) -> Maybe<&2, Mask>:
  +m = along(n, a, b, empty())
  Bool.pick(Maybe<&2, Mask>, valid(n, a, b, m), Some{m}, None{})

def intact(o: Occupancy) -> Bool:
  match o:
    case Cells{_,v}: v

def cells(o: Occupancy) -> Mask:
  match o:
    case Cells{x,_}: x

def answer(on: Bool, m: Mask, o: Occupancy) -> Maybe<&2,Bool>:
  match on:
    case False{}: None{}
    case True{}: Some{disjoint(m,cells(o))}

def fast(ray: Maybe<&2, Mask>, +o: Occupancy) -> Maybe<&2,Bool>:
  match ray:
    case None{}: None{}
    case Some{m}: answer(intact(o),m,o)

def choose(short: Maybe<&2,Bool>, t: B.Board, a: U32, b: U32) -> Bool:
  match short:
    case Some{x}: x
    case None{}: Safety.line(True{}, t, a, b)

def free(t: B.Board, a: U32, b: U32, ray: Maybe<&2, Mask>, o: Occupancy) -> Bool:
  choose(fast(ray, o), t, a, b)

def marked(+s: U32, +o: Occupancy) ->
    {cells(mark(s,o)) == union(square(s),cells(o)) : Mask}:
  match o:
    case Cells{_,_}: {==}

def valid_mark(+s: U32, +o: Occupancy, yes: {intact(mark(s,o)) == True{} : Bool}) ->
    {U32.is_lt(s,64) && intact(o) == True{} : Bool}:
  match o:
    case Cells{_,_}: yes

def opposite(+hit: Bool, +missed: Bool, ok: {Bool.xor(hit,missed) == True{} : Bool}) ->
    {missed == Bool.not(hit) : Bool}:
  match hit missed:
    case False{} False{}: ok
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: Equal.sym(Bool,False{},True{},ok)

def certified(+n: Nat, +a: U32, +b: U32, +m: Mask, +xs: S.Men, +eq: {n == 64n : Nat}, +good: {valid(n, a, b, m) == True{} : Bool},
              ok: {intact(collect(xs)) == True{} : Bool}) ->
    {disjoint(m,cells(collect(xs))) == Safety.fold(~Safety.Ray, ~Safety.clear, Safety.Ray{a, b}, xs, True{}) : Bool}:
  match xs:
    case Nil{}: empty_part(m)
    case S.Man{+s, _, _} <> +rest:
      +o = collect(rest)
      +t = cells(o)
      +off = disjoint(m,square(s))
      +f = Safety.fold(~Safety.Ray,~Safety.clear,Safety.Ray{a,b},rest,True{})
      +on = valid_mark(s,o,ok)
      inside = K.and_left(U32.is_lt(s,64),intact(o),on)
      tail = K.and_right(U32.is_lt(s,64),intact(o),on)
      one = Range.take(~Segment,~covers,n,Segment{a,b,m},s,eq,inside,accepted(n,Segment{a,b,m},True{},good))
      %Equal.sym(Mask,cells(mark(s,o)),union(square(s),t),marked(s,o)) :
        {disjoint(m,_) == Bool.not(C.between(a,b,s)) && f : Bool}
      %Equal.sym(Bool,disjoint(m,union(square(s),t)),off && disjoint(m,t),separate_all(m,square(s),t)) :
        {_ == Bool.not(C.between(a,b,s)) && f : Bool}
      %opposite(C.between(a,b,s),off,one) :
        {off && disjoint(m,t) == _ && f : Bool}
      Equal.cong(Bool,Bool,x => off && x,disjoint(m,t),f,certified(n,a,b,m,rest,eq,good,tail))

def choice(+n: Nat, +a: U32, +b: U32, +m: Mask, +t: B.Board, +on: Bool, +eq: {n == 64n : Nat},
           good: {valid(n,a,b,m) == True{} : Bool}, ok: {intact(occupied(t)) == on : Bool}) ->
    {choose(answer(on,m,occupied(t)),t,a,b) == Safety.line(True{},t,a,b) : Bool}:
  match on:
    case False{}: {==}
    case True{}:
      +xs = B.men(t)
      +fold = Safety.fold(~Safety.Ray,~Safety.clear,Safety.Ray{a,b},xs,True{})
      pass = Equal.trans(Bool,intact(collect(xs)),intact(occupied(t)),True{},
        Equal.cong(Occupancy,Bool,intact,collect(xs),occupied(t),Equal.sym(Occupancy,occupied(t),collect(xs),collected(t))),ok)
      %Equal.sym(Occupancy,occupied(t),collect(xs),collected(t)) :
        {disjoint(m,cells(_)) == Safety.line(True{},t,a,b) : Bool}
      Equal.trans(Bool,disjoint(m,cells(collect(xs))),fold,Safety.line(True{},t,a,b),certified(n,a,b,m,xs,eq,good,pass),
        Equal.sym(Bool,Safety.line(True{},t,a,b),fold,Safety.visited(~Safety.Ray,~Safety.clear,Safety.Ray{a,b},t,True{})))

def hint_exact(+n: Nat, +a: U32, +b: U32, +t: B.Board, +m: Mask, +ok: Bool, +eq: {n == 64n : Nat}, good: {valid(n, a, b, m) == ok : Bool}) ->
    {free(t, a, b, Bool.pick(Maybe<&2, Mask>, ok, Some{m}, None{}), occupied(t)) == Safety.line(True{}, t, a, b) : Bool}:
  match ok:
    case False{}: {==}
    case True{}: choice(n, a, b, m, t, intact(occupied(t)), eq, good, {==})

def exact(+n: Nat, +a: U32, +b: U32, +t: B.Board, +eq: {n == 64n : Nat}) ->
    {free(t, a, b, hint(n, a, b), occupied(t)) == Safety.line(True{}, t, a, b) : Bool}:
  +m = along(n, a, b, empty())
  hint_exact(n, a, b, t, m, valid(n, a, b, m), eq, {==})
