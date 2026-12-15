import Base
import ../laws/laws.bend as L
import ./clock_profile.bend as P
import ./graph_profiles.bend as Q
import ./packed_wdl.bend as Pack
import ./wdl_trie.bend as T
import ./table_address.bend as A
import ./bit_laws.bend as Bits
import ./king_safety.bend as K
import ./kvk_move.bend as Move

# Read the 16 clock-zero scores in a block directly from their profiles.
# Keeping the two child checks local avoids constructing a second full
# tree and then traversing it again to validate the packed representation.
type Group is Data:
  Codes{bits: U32, valid: Bool}

def mask(d: Nat) -> U32:
  match d:
    case 0n: 3
    case 1n: 15
    case 2n: 255
    case 3n: 65535
    case _: 4294967295

def part(h: Bool, +d: Nat, u: U32) -> U32:
  U32.and(T.section(h, d, u), mask(d))

def combine(+d: Nat, a: Group, b: Group) -> Group:
  match a b:
    case Codes{+x, l} Codes{+y, r}:
      +u = U32.or(x, U32.shln(y, T.shift(d)))
      Codes{u, (l && r) && (U32.is_eq(part(False{}, d, u), x) && U32.is_eq(part(True{}, d, u), y))}

def single(t: Q.Ranks) -> Group:
  match t:
    case Q.Rank{p}: Codes{Pack.code(P.value(100n, p)), True{}}
    case _: Codes{0, False{}}

def step(~lower: Q.Ranks -> Group, d: Nat, +t: Q.Ranks) -> Group:
  match t:
    case Q.Rank{_}:
      +v = lower(t)
      combine(d, v, v)
    case Q.Branch{l, r}: combine(d, lower(l), lower(r))
    case Q.Quad{a, b, c, e}: combine(d, lower(Q.Branch{a, b}), lower(Q.Branch{c, e}))

def two(t: Q.Ranks) -> Group: step(~single, 0n, t)
def four(t: Q.Ranks) -> Group: step(~two, 1n, t)
def eight(t: Q.Ranks) -> Group: step(~four, 2n, t)
def sixteen(t: Q.Ranks) -> Group: step(~eight, 3n, t)

def write(t: Q.Ranks, e: Group) -> T.Table:
  match e:
    case Codes{b, True{}}: T.Packed{3n, b}
    case Codes{_, False{}}: Q.project(100n, t)

def project(n: Nat, +t: Q.Ranks) -> T.Table:
  match n t:
    case _ Q.Rank{p}: T.Uniform{P.value(100n, p)}
    case 0n _: Q.project(100n, t)
    case 1n _: Q.project(100n, t)
    case 2n _: Q.project(100n, t)
    case 3n _: Q.project(100n, t)
    case 4n _: write(t, sixteen(t))
    case 5n++d _:
      l r = project(4n+d, Q.child(False{}, t)) project(4n+d, Q.child(True{}, t))
      T.group(l, r)

# High bits belong to neighbouring groups. After selecting a child,
# intersecting with the child's mask removes them.
def section(+h: Bool, +d: Nat, +u: U32, +v: U32) ->
    {T.section(h, d, U32.and(u, v)) == U32.and(T.section(h, d, u), T.section(h, d, v)) : U32}:
  match h:
    case False{}: {==}
    case True{}: Bits.shrn_and(T.shift(d), u, v)

def trim(+h: Bool, +d: Nat, +w: U32, +u: U32, +v: U32, fit: {part(h, d, mask(1n+d)) == mask(d) : U32},
         whole: {U32.and(w, mask(1n+d)) == u : U32}, eq: {U32.is_eq(part(h, d, u), v) == True{} : Bool}) ->
    {part(h, d, w) == v : U32}:
  +m = mask(1n+d)
  +l = T.section(h, d, w)
  +r = T.section(h, d, m)
  %Move.eq_u32(part(h, d, u), v, eq) : {part(h, d, w) == _ : U32}
  %whole : {part(h, d, w) == part(h, d, _) : U32}
  %Equal.sym(U32, T.section(h, d, U32.and(w, m)), U32.and(l, r), section(h, d, w, m)) :
    {part(h, d, w) == U32.and(_, mask(d)) : U32}
  %Equal.sym(U32, U32.and(U32.and(l, r), mask(d)), U32.and(l, U32.and(r, mask(d))), Bits.intersect(l, r, mask(d))) :
    {part(h, d, w) == _ : U32}
  %fit : {U32.and(l, _) == U32.and(l, U32.and(r, mask(d))) : U32}
  {==}

def Fits(+d: Nat) -> Data:
  Sigma<&2, &2, {part(False{}, d, mask(1n+d)) == mask(d) : U32}, _ => {part(True{}, d, mask(1n+d)) == mask(d) : U32}>

def Sound(-score: @+k:A.Key -> L.WDL, +n: Nat, +bit: A.Key, +prefix: A.Key, e: Group) -> Type:
  match e:
    case Codes{b, v}: @+w:U32 -> {v == True{} : Bool} -> {U32.and(w, mask(n)) == b : U32} -> T.Good(score, n, bit, prefix, T.packed(n, w))

def combined(-score: @+k:A.Key -> L.WDL, +d: Nat, +bit: A.Key, +prefix: A.Key, +l: Group, +r: Group, +fit: Fits(d),
             left: Sound(score, d, A.double(bit), prefix, l), right: Sound(score, d, A.double(bit), A.combine(prefix, bit), r)) ->
    Sound(score, 1n+d, bit, prefix, combine(d, l, r)):
  match l r:
    case Codes{+x, +a} Codes{+y, +b}:
      (low, high) = fit
      +u = U32.or(x, U32.shln(y, T.shift(d)))
      +f = U32.is_eq(part(False{}, d, u), x)
      +g = U32.is_eq(part(True{}, d, u), y)
      +w => +ok => +whole =>
        +both = K.and_left(a && b, f && g, ok)
        +eq = K.and_right(a && b, f && g, ok)
        (left(w, K.and_left(a, b, both), trim(False{}, d, w, u, x, low, whole, K.and_left(f, g, eq))),
         right(T.section(True{}, d, w), K.and_right(a, b, both), trim(True{}, d, w, u, y, high, whole, K.and_right(f, g, eq))))

def literal(+v: L.WDL) -> {T.score_of(Pack.code(v)) == v : L.WDL}:
  match v:
    case L.Draw{}: {==}
    case L.Win{}: {==}
    case L.Loss{}: {==}

def result(+v: L.WDL, +w: U32, match_code: {U32.and(w, 3) == Pack.code(v) : U32}) ->
    {T.packed(0n, w) == T.Uniform{v} : T.Table}:
  %Equal.sym(U32, U32.and(w, 3), Pack.code(v), match_code) : {T.Uniform{T.score_of(_)} == T.Uniform{v} : T.Table}
  Equal.cong(L.WDL, T.Table, x => T.Uniform{x}, T.score_of(Pack.code(v)), v, literal(v))

def single_good(-score: @+k:A.Key -> L.WDL, +bit: A.Key, +prefix: A.Key, +t: Q.Ranks,
                good: T.Good(score, 0n, bit, prefix, Q.project(100n, t))) ->
    Sound(score, 0n, bit, prefix, single(t)):
  match t:
    case Q.Rank{+p}:
      +v = P.value(100n, p)
      +w => ok => eq => Equal.trans(T.Table, T.packed(0n, w), T.Uniform{v}, T.Uniform{score(prefix)}, result(v, w, eq), good)
    case Q.Branch{_, _}: +w => bad => eq => Empty.absurd(T.Good(score, 0n, bit, prefix, T.packed(0n, w)), Move.absurd_bool(bad))
    case Q.Quad{_, _, _, _}: +w => bad => eq => Empty.absurd(T.Good(score, 0n, bit, prefix, T.packed(0n, w)), Move.absurd_bool(bad))

def stepped(~lower: Q.Ranks -> Group, +d: Nat, +t: Q.Ranks) ->
    {step(~lower, d, t) == combine(d, lower(Q.child(False{}, t)), lower(Q.child(True{}, t))) : Group}:
  match t:
    case Q.Rank{_}: {==}
    case Q.Branch{_, _}: {==}
    case Q.Quad{_, _, _, _}: {==}

def smaller(-score: @+k:A.Key -> L.WDL, +d: Nat, +bit: A.Key, +prefix: A.Key, +h: Bool, +t: Q.Ranks,
            good: T.Good(score, d, bit, prefix, T.child(h, Q.project(100n, t)))) ->
    T.Good(score, d, bit, prefix, Q.project(100n, Q.child(h, t))):
  %Q.projected_child(100n, h, t) : T.Good(score, d, bit, prefix, _)
  good

def step_good(~lower: Q.Ranks -> Group, -score: @+k:A.Key -> L.WDL, +d: Nat, +bit: A.Key, +prefix: A.Key, +t: Q.Ranks, fit: Fits(d),
              left: Sound(score, d, A.double(bit), prefix, lower(Q.child(False{}, t))),
              right: Sound(score, d, A.double(bit), A.combine(prefix, bit), lower(Q.child(True{}, t)))) ->
    Sound(score, 1n+d, bit, prefix, step(~lower, d, t)):
  +l = lower(Q.child(False{}, t))
  +r = lower(Q.child(True{}, t))
  %Equal.sym(Group, step(~lower, d, t), combine(d, l, r), stepped(~lower, d, t)) : Sound(score, 1n+d, bit, prefix, _)
  combined(score, d, bit, prefix, l, r, fit, left, right)

def two_good(-score: @+k:A.Key -> L.WDL, +bit: A.Key, +prefix: A.Key, +t: Q.Ranks,
             good: T.Good(score, 1n, bit, prefix, Q.project(100n, t))) ->
    Sound(score, 1n, bit, prefix, two(t)):
  (l, r) = good
  +b = A.double(bit)
  +k = A.combine(prefix, bit)
  step_good(~single, score, 0n, bit, prefix, t, ({==}, {==}),
    single_good(score, b, prefix, Q.child(False{}, t), smaller(score, 0n, b, prefix, False{}, t, l)),
    single_good(score, b, k, Q.child(True{}, t), smaller(score, 0n, b, k, True{}, t, r)))

def four_good(-score: @+k:A.Key -> L.WDL, +bit: A.Key, +prefix: A.Key, +t: Q.Ranks,
             good: T.Good(score, 2n, bit, prefix, Q.project(100n, t))) ->
    Sound(score, 2n, bit, prefix, four(t)):
  (l, r) = good
  +b = A.double(bit)
  +k = A.combine(prefix, bit)
  step_good(~two, score, 1n, bit, prefix, t, ({==}, {==}),
    two_good(score, b, prefix, Q.child(False{}, t), smaller(score, 1n, b, prefix, False{}, t, l)),
    two_good(score, b, k, Q.child(True{}, t), smaller(score, 1n, b, k, True{}, t, r)))

def eight_good(-score: @+k:A.Key -> L.WDL, +bit: A.Key, +prefix: A.Key, +t: Q.Ranks,
             good: T.Good(score, 3n, bit, prefix, Q.project(100n, t))) ->
    Sound(score, 3n, bit, prefix, eight(t)):
  (l, r) = good
  +b = A.double(bit)
  +k = A.combine(prefix, bit)
  step_good(~four, score, 2n, bit, prefix, t, ({==}, {==}),
    four_good(score, b, prefix, Q.child(False{}, t), smaller(score, 2n, b, prefix, False{}, t, l)),
    four_good(score, b, k, Q.child(True{}, t), smaller(score, 2n, b, k, True{}, t, r)))

def sixteen_good(-score: @+k:A.Key -> L.WDL, +bit: A.Key, +prefix: A.Key, +t: Q.Ranks,
             good: T.Good(score, 4n, bit, prefix, Q.project(100n, t))) ->
    Sound(score, 4n, bit, prefix, sixteen(t)):
  (l, r) = good
  +b = A.double(bit)
  +k = A.combine(prefix, bit)
  step_good(~eight, score, 3n, bit, prefix, t, ({==}, {==}),
    eight_good(score, b, prefix, Q.child(False{}, t), smaller(score, 3n, b, prefix, False{}, t, l)),
    eight_good(score, b, k, Q.child(True{}, t), smaller(score, 3n, b, k, True{}, t, r)))

def written(-score: @+k:A.Key -> L.WDL, +bit: A.Key, +prefix: A.Key, +t: Q.Ranks, +e: Group,
            good: T.Good(score, 4n, bit, prefix, Q.project(100n, t)), certificate: Sound(score, 4n, bit, prefix, e)) ->
    T.Good(score, 4n, bit, prefix, write(t, e)):
  match e:
    case Codes{+b, True{}}: certificate(b, {==}, Bits.full(b))
    case Codes{_, False{}}: good

def valid(-score: @+k:A.Key -> L.WDL, +n: Nat, +bit: A.Key, +prefix: A.Key, +t: Q.Ranks,
          +good: T.Good(score, n, bit, prefix, Q.project(100n, t))) ->
    T.Good(score, n, bit, prefix, project(n, t)):
  match n t:
    case _ Q.Rank{_}: good
    case 0n Q.Branch{_, _}: good
    case 0n Q.Quad{_, _, _, _}: good
    case 1n Q.Branch{_, _}: good
    case 1n Q.Quad{_, _, _, _}: good
    case 2n Q.Branch{_, _}: good
    case 2n Q.Quad{_, _, _, _}: good
    case 3n Q.Branch{_, _}: good
    case 3n Q.Quad{_, _, _, _}: good
    case 4n Q.Branch{_, _}: written(score, bit, prefix, t, sixteen(t), good, sixteen_good(score, bit, prefix, t, good))
    case 4n Q.Quad{_, _, _, _}: written(score, bit, prefix, t, sixteen(t), good, sixteen_good(score, bit, prefix, t, good))
    case 5n++d Q.Branch{_, _}:
      (l, r) = good
      +b = A.double(bit)
      +k = A.combine(prefix, bit)
      +x = Q.child(False{}, t)
      +y = Q.child(True{}, t)
      T.groups(score, 4n+d, bit, prefix, project(4n+d, x), project(4n+d, y),
        valid(score, 4n+d, b, prefix, x, smaller(score, 4n+d, b, prefix, False{}, t, l)),
        valid(score, 4n+d, b, k, y, smaller(score, 4n+d, b, k, True{}, t, r)))

    case 5n++d Q.Quad{_, _, _, _}:
      (l, r) = good
      +b = A.double(bit)
      +k = A.combine(prefix, bit)
      +x = Q.child(False{}, t)
      +y = Q.child(True{}, t)
      T.groups(score, 4n+d, bit, prefix, project(4n+d, x), project(4n+d, y),
        valid(score, 4n+d, b, prefix, x, smaller(score, 4n+d, b, prefix, False{}, t, l)),
        valid(score, 4n+d, b, k, y, smaller(score, 4n+d, b, k, True{}, t, r)))
