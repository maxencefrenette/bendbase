import Base

# Identities on the little-endian words used to assemble table addresses.
def zero_bits(+n: Nat, +word: Word(n)) -> {Word.or(n, Word.zero(n), word) == word : Word(n)}:
  match n:
    case 0n:
      match word:
        case WNil{}: {==}
    case 1n++j:
      match word:
        case WCon{+b, +tail}: Equal.cong(Word(j), Word(1n+j), t => WCon{b, t}, Word.or(j, Word.zero(j), tail), tail, zero_bits(j, tail))

def or_zero(+v: U32) -> {U32.or(0, v) == v : U32}:
  match v:
    case U32{+x}: Equal.cong(Word(32n), U32, w => U32{w}, Word.or(32n, Word.zero(32n), x), x, zero_bits(32n, x))

def joined(+x: Bool, +y: Bool, +z: Bool) -> {(x || y) || z == x || (y || z) : Bool}:
  match x:
    case True{}: {==}
    case False{}: {==}

def joined_bits(+n: Nat, +x: Word(n), +y: Word(n), +z: Word(n)) ->
    {Word.or(n, Word.or(n, x, y), z) == Word.or(n, x, Word.or(n, y, z)) : Word(n)}:
  match n:
    case 0n:
      match x y z:
        case WNil{} WNil{} WNil{}: {==}
    case 1n++j:
      match x y z:
        case WCon{+a, +u} WCon{+b, +v} WCon{+c, +w}:
          %joined(a, b, c) : {Word.or(1n+j, Word.or(1n+j, x, y), z) == WCon{_, Word.or(j, u, Word.or(j, v, w))} : Word(1n+j)}
          %joined_bits(j, u, v, w) : {Word.or(1n+j, Word.or(1n+j, x, y), z) == WCon{(a || b) || c, _} : Word(1n+j)}
          {==}

def combined(+x: U32, +y: U32, +z: U32) ->
    {U32.or(U32.or(x, y), z) == U32.or(x, U32.or(y, z)) : U32}:
  match x y z:
    case U32{+a} U32{+b} U32{+c}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.or(32n, Word.or(32n, a, b), c), Word.or(32n, a, Word.or(32n, b, c)), joined_bits(32n, a, b, c))

def crossed(+a: Bool, +b: Bool, +c: Bool, +d: Bool) ->
    {(a || b) || (c || d) == (a || c) || (b || d) : Bool}:
  match a b c:
    case True{} _ _: {==}
    case False{} True{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def cross_bits(+n: Nat, +x: Word(n), +y: Word(n), +z: Word(n), +t: Word(n)) ->
    {Word.or(n, Word.or(n, x, y), Word.or(n, z, t)) == Word.or(n, Word.or(n, x, z), Word.or(n, y, t)) : Word(n)}:
  match n:
    case 0n: {==}
    case 1n++j:
      match x y z t:
        case WCon{+a, +p} WCon{+b, +q} WCon{+c, +r} WCon{+d, +s}:
          %crossed(a, b, c, d) : {Word.or(n, Word.or(n, x, y), Word.or(n, z, t)) == WCon{_, Word.or(j, Word.or(j, p, r), Word.or(j, q, s))} : Word(n)}
          Equal.cong(Word(j), Word(n), u => WCon{(a || b) || (c || d), u}, Word.or(j, Word.or(j, p, q), Word.or(j, r, s)),
            Word.or(j, Word.or(j, p, r), Word.or(j, q, s)), cross_bits(j, p, q, r, s))

def cross(+a: U32, +b: U32, +c: U32, +d: U32) ->
    {U32.or(U32.or(a, b), U32.or(c, d)) == U32.or(U32.or(a, c), U32.or(b, d)) : U32}:
  match a b c d:
    case U32{+p} U32{+q} U32{+r} U32{+s}:
      Equal.cong(Word(32n), U32, x => U32{x}, Word.or(32n, Word.or(32n, p, q), Word.or(32n, r, s)),
        Word.or(32n, Word.or(32n, p, r), Word.or(32n, q, s)), cross_bits(32n, p, q, r, s))

def zero_mask(+n: Nat, +x: Word(n)) -> {Word.and(n, Word.zero(n), x) == Word.zero(n) : Word(n)}:
  match n:
    case 0n: {==}
    case 1n++j:
      match x:
        case WCon{_, +r}: Equal.cong(Word(j), Word(n), t => WCon{False{}, t}, Word.and(j, Word.zero(j), r), Word.zero(j), zero_mask(j, r))

def masked_zero(+v: U32) -> {U32.and(0, v) == 0 : U32}:
  match v:
    case U32{+x}: Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, Word.zero(32n), x), Word.zero(32n), zero_mask(32n, x))

def pad_or(+n: Nat, +x: Word(n), +y: Word(n)) ->
    {Word.shr.pad(n, Word.or(n, x, y)) == Word.or(1n+n, Word.shr.pad(n, x), Word.shr.pad(n, y)) : Word(1n+n)}:
  match n:
    case 0n:
      match x y:
        case WNil{} WNil{}: {==}
    case 1n++j:
      match x y:
        case WCon{+a, +l} WCon{+b, +r}:
          Equal.cong(Word(1n+j), Word(1n+n), t => WCon{a || b, t}, Word.shr.pad(j, Word.or(j, l, r)),
            Word.or(1n+j, Word.shr.pad(j, l), Word.shr.pad(j, r)), pad_or(j, l, r))

def shr_or(+x: U32, +y: U32) ->
    {U32.shr(U32.or(x, y)) == U32.or(U32.shr(x), U32.shr(y)) : U32}:
  match x y:
    case U32{WCon{_, +a}} U32{WCon{_, +b}}:
      Equal.cong(Word(32n), U32, t => U32{t}, Word.shr.pad(31n, Word.or(31n, a, b)),
        Word.or(32n, Word.shr.pad(31n, a), Word.shr.pad(31n, b)), pad_or(31n, a, b))

def shrn_or(+n: Nat, +x: U32, +y: U32) ->
    {U32.shrn(U32.or(x, y), n) == U32.or(U32.shrn(x, n), U32.shrn(y, n)) : U32}:
  match n:
    case 0n: {==}
    case 1n++j:
      %Equal.sym(U32, U32.shrn(U32.or(x, y), j), U32.or(U32.shrn(x, j), U32.shrn(y, j)), shrn_or(j, x, y)) :
        {U32.shr(_) == U32.or(U32.shrn(x, n), U32.shrn(y, n)) : U32}
      shr_or(U32.shrn(x, j), U32.shrn(y, j))

def put_or(+n: Nat, +a: Bool, +b: Bool, +x: Word(n), +y: Word(n)) ->
    {Word.shl.put(n, a || b, Word.or(n, x, y)) == Word.or(n, Word.shl.put(n, a, x), Word.shl.put(n, b, y)) : Word(n)}:
  match n:
    case 0n: {==}
    case 1n++j:
      match x y:
        case WCon{+c, +l} WCon{+d, +r}:
          Equal.cong(Word(j), Word(n), t => WCon{a || b, t}, Word.shl.put(j, c || d, Word.or(j, l, r)),
            Word.or(j, Word.shl.put(j, c, l), Word.shl.put(j, d, r)), put_or(j, c, d, l, r))

def pad_and(+n: Nat, +x: Word(n), +y: Word(n)) ->
    {Word.shr.pad(n, Word.and(n, x, y)) == Word.and(1n+n, Word.shr.pad(n, x), Word.shr.pad(n, y)) : Word(1n+n)}:
  match n:
    case 0n:
      match x y:
        case WNil{} WNil{}: {==}
    case 1n++j:
      match x y:
        case WCon{+a, +l} WCon{+b, +r}:
          Equal.cong(Word(1n+j), Word(1n+n), t => WCon{a && b, t}, Word.shr.pad(j, Word.and(j, l, r)),
            Word.and(1n+j, Word.shr.pad(j, l), Word.shr.pad(j, r)), pad_and(j, l, r))

def shr_and(+x: U32, +y: U32) ->
    {U32.shr(U32.and(x, y)) == U32.and(U32.shr(x), U32.shr(y)) : U32}:
  match x y:
    case U32{WCon{_, +a}} U32{WCon{_, +b}}:
      Equal.cong(Word(32n), U32, t => U32{t}, Word.shr.pad(31n, Word.and(31n, a, b)),
        Word.and(32n, Word.shr.pad(31n, a), Word.shr.pad(31n, b)), pad_and(31n, a, b))

def shrn_and(+n: Nat, +x: U32, +y: U32) ->
    {U32.shrn(U32.and(x, y), n) == U32.and(U32.shrn(x, n), U32.shrn(y, n)) : U32}:
  match n:
    case 0n: {==}
    case 1n++j:
      %Equal.sym(U32, U32.shrn(U32.and(x, y), j), U32.and(U32.shrn(x, j), U32.shrn(y, j)), shrn_and(j, x, y)) :
        {U32.shr(_) == U32.and(U32.shrn(x, n), U32.shrn(y, n)) : U32}
      shr_and(U32.shrn(x, j), U32.shrn(y, j))

def put_and(+n: Nat, +a: Bool, +b: Bool, +x: Word(n), +y: Word(n)) ->
    {Word.shl.put(n, a && b, Word.and(n, x, y)) == Word.and(n, Word.shl.put(n, a, x), Word.shl.put(n, b, y)) : Word(n)}:
  match n:
    case 0n: {==}
    case 1n++j:
      match x y:
        case WCon{+c, +l} WCon{+d, +r}:
          Equal.cong(Word(j), Word(n), t => WCon{a && b, t}, Word.shl.put(j, c && d, Word.and(j, l, r)),
            Word.and(j, Word.shl.put(j, c, l), Word.shl.put(j, d, r)), put_and(j, c, d, l, r))

def shl_or(+x: U32, +y: U32) ->
    {U32.shl(U32.or(x, y)) == U32.or(U32.shl(x), U32.shl(y)) : U32}:
  match x y:
    case U32{WCon{+a, +l}} U32{WCon{+b, +r}}:
      Equal.cong(Word(31n), U32, t => U32{WCon{False{}, t}}, Word.shl.put(31n, a || b, Word.or(31n, l, r)),
        Word.or(31n, Word.shl.put(31n, a, l), Word.shl.put(31n, b, r)), put_or(31n, a, b, l, r))

# Taking the lower n bits undoes the extra high zero of a right shift.
def take(n: Nat, x: Word(1n+n)) -> Word(n):
  match x:
    case WCon{a, t}: Word.shl.put(n, a, t)

def shorter(+n: Nat, +a: Bool, +w: Word(1n+n), +v: Word(n), ok: {take(n, w) == v : Word(n)}) ->
    {Word.shl.put(1n+n, a, w) == WCon{a, v} : Word(1n+n)}:
  match w:
    case WCon{_, _}: Equal.cong(Word(n), Word(1n+n), x => WCon{a, x}, take(n, w), v, ok)

def take_pad(+n: Nat, +v: Word(n)) -> {take(n, Word.shr.pad(n, v)) == v : Word(n)}:
  match n:
    case 0n:
      match v:
        case WNil{}: {==}
    case 1n++j:
      match v:
        case WCon{+a, +r}:
          shorter(j, a, Word.shr.pad(j, r), r, take_pad(j, r))

def take_and(+n: Nat, +m: Word(1n+n), +x: Word(1n+n)) ->
    {take(n, Word.and(1n+n, m, x)) == Word.and(n, take(n, m), take(n, x)) : Word(n)}:
  match m x:
    case WCon{+a, +l} WCon{+b, +r}: put_and(n, a, b, l, r)

def first(x: U32) -> Bool:
  match x:
    case U32{WCon{b, _}}: b

def insert(b: Bool, x: U32) -> U32:
  match x:
    case U32{w}: U32{WCon{b, take(31n, w)}}

def single(b: Bool) -> U32: U32{WCon{b, Word.zero(31n)}}

def pushed(+b: Bool, +x: U32) -> {U32.or(single(b), U32.shl(x)) == insert(b, x) : U32}:
  match b x:
    case True{} U32{WCon{+a, +t}}:
      +p = Word.shl.put(31n, a, t)
      Equal.cong(Word(31n), U32, v => U32{WCon{True{}, v}}, Word.or(31n, Word.zero(31n), p), p, zero_bits(31n, p))
    case False{} U32{WCon{+a, +t}}:
      +p = Word.shl.put(31n, a, t)
      Equal.cong(Word(31n), U32, v => U32{WCon{False{}, v}}, Word.or(31n, Word.zero(31n), p), p, zero_bits(31n, p))

def first_test(+b: Bool) -> {U32.is_ne(single(b), 0) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def masked_out(+n: Nat, +w: Word(n)) -> {Word.and(n, w, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n:
    case 0n: {==}
    case 1n++j:
      match w:
        case WCon{False{}, +t}: Equal.cong(Word(j), Word(n), x => WCon{False{}, x}, Word.and(j, t, Word.zero(j)), Word.zero(j), masked_out(j, t))
        case WCon{True{}, +t}: Equal.cong(Word(j), Word(n), x => WCon{False{}, x}, Word.and(j, t, Word.zero(j)), Word.zero(j), masked_out(j, t))

def isolate(+b: Bool, +t: Word(31n)) -> {U32.and(U32{WCon{b, t}}, 1) == single(b) : U32}:
  match b:
    case True{}: Equal.cong(Word(31n), U32, v => U32{WCon{b, v}}, Word.and(31n, t, Word.zero(31n)), Word.zero(31n), masked_out(31n, t))
    case False{}: Equal.cong(Word(31n), U32, v => U32{WCon{b, v}}, Word.and(31n, t, Word.zero(31n)), Word.zero(31n), masked_out(31n, t))

def odd(+k: U32) -> {U32.is_ne(U32.and(k, 1), 0) == first(k) : Bool}:
  match k:
    case U32{WCon{+b, +t}}:
      %Equal.sym(U32, U32.and(k, 1), single(b), isolate(b, t)) : {U32.is_ne(_, 0) == b : Bool}
      first_test(b)

def masked(+m: U32, +k: U32) -> {insert(first(k), U32.and(m, U32.shr(k))) == U32.and(insert(True{}, m), k) : U32}:
  match m k:
    case U32{+x} U32{WCon{+b, +t}}:
      +y = Word.shr.pad(31n, t)
      %take_pad(31n, t) : {insert(b, U32.and(m, U32.shr(k))) == U32{WCon{b, Word.and(31n, take(31n, x), _)}} : U32}
      Equal.cong(Word(31n), U32, v => U32{WCon{b, v}}, take(31n, Word.and(32n, x, y)),
        Word.and(31n, take(31n, x), take(31n, y)), take_and(31n, x, y))

def and_assoc(+a: Bool, +b: Bool, +c: Bool) -> {(a && b) && c == a && (b && c) : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

def intersections(+n: Nat, +x: Word(n), +y: Word(n), +z: Word(n)) ->
    {Word.and(n, Word.and(n, x, y), z) == Word.and(n, x, Word.and(n, y, z)) : Word(n)}:
  match n:
    case 0n: {==}
    case 1n++j:
      match x y z:
        case WCon{+a, +u} WCon{+b, +v} WCon{+c, +w}:
          %and_assoc(a, b, c) : {Word.and(n, Word.and(n, x, y), z) == WCon{_, Word.and(j, u, Word.and(j, v, w))} : Word(n)}
          Equal.cong(Word(j), Word(n), t => WCon{(a && b) && c, t}, Word.and(j, Word.and(j, u, v), w),
            Word.and(j, u, Word.and(j, v, w)), intersections(j, u, v, w))

def intersect(+x: U32, +y: U32, +z: U32) ->
    {U32.and(U32.and(x, y), z) == U32.and(x, U32.and(y, z)) : U32}:
  match x y z:
    case U32{+a} U32{+b} U32{+c}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, Word.and(32n, a, b), c), Word.and(32n, a, Word.and(32n, b, c)), intersections(32n, a, b, c))

def all_bits(+n: Nat, +x: Word(n)) -> {Word.and(n, x, Word.not(n, Word.zero(n))) == x : Word(n)}:
  match n:
    case 0n:
      match x:
        case WNil{}: {==}
    case 1n++j:
      match x:
        case WCon{True{}, +v}: Equal.cong(Word(j), Word(n), t => WCon{True{}, t}, Word.and(j, v, Word.not(j, Word.zero(j))), v, all_bits(j, v))
        case WCon{False{}, +v}: Equal.cong(Word(j), Word(n), t => WCon{False{}, t}, Word.and(j, v, Word.not(j, Word.zero(j))), v, all_bits(j, v))

def full(+u: U32) -> {U32.and(u, 4294967295) == u : U32}:
  match u:
    case U32{+x}: Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, x, Word.not(32n, Word.zero(32n))), x, all_bits(32n, x))
