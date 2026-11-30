import Base
import ../laws/material.bend as M
import ./four_man_material.bend as A
import ./five_man_index.bend as I
import ./pawn_index.bend as Pawn
import ./pawn_schedule.bend as Small

def Classes() -> Data: List<&2, M.Class>

def pawns(c: M.Class) -> Nat:
  match c:
    case M.Versus{M.Army{_, _, _, _, p}, M.Army{_, _, _, _, q}}: Nat.add(p, q)

# A side may lose native officers or gain them by spending its pawns.
# Choose the final counts directly, so identical pawns do not generate
# the same promoted army once for every order of promotions.
type Holdings is Data:
  Holding{army: M.Side, pawns_left: Nat}

def set_officer(x: A.Piece, number: Nat, army: M.Side) -> M.Side:
  match x army:
    case A.Queen{} M.Army{_, r, b, n, p}: M.Army{number, r, b, n, p}
    case A.Rook{} M.Army{q, _, b, n, p}: M.Army{q, number, b, n, p}
    case A.Bishop{} M.Army{q, r, _, n, p}: M.Army{q, r, number, n, p}
    case A.Knight{} M.Army{q, r, b, _, p}: M.Army{q, r, b, number, p}

def counts(n: Nat, +kind: A.Piece, +native: Nat, +army: M.Side, +pawns_left: Nat, tail: List<&2, Holdings>) -> List<&2, Holdings>:
  match n:
    case 0n: tail
    case 1n++j:
      Holding{set_officer(kind, j, army), Nat.sub(pawns_left, Nat.sub(j, native))} <> counts(j, kind, native, army, pawns_left, tail)

def officers(+kind: A.Piece, +native: Nat, xs: List<&2, Holdings>) -> List<&2, Holdings>:
  match xs:
    case Nil{}: []
    case Holding{army, +p} <> rest:
      counts(1n+Nat.add(native, p), kind, native, army, p, officers(kind, native, rest))

def pawn_counts(n: Nat, +army: M.Side, tail: List<&2, M.Side>) -> List<&2, M.Side>:
  match n army:
    case 0n _: tail
    case 1n++j M.Army{+q, +r, +b, +k, _}: M.Army{q, r, b, k, j} <> pawn_counts(j, M.Army{q, r, b, k, 0n}, tail)

def finish(xs: List<&2, Holdings>) -> List<&2, M.Side>:
  match xs:
    case Nil{}: []
    case Holding{army, p} <> rest: pawn_counts(1n+p, army, finish(rest))

def armies(side: M.Side) -> List<&2, M.Side>:
  match side:
    case M.Army{q, r, b, n, p}:
      start = {[Holding{M.Army{0n, 0n, 0n, 0n, 0n}, p}] : List<&2, Holdings>}
      finish(officers(A.Knight{}, n, officers(A.Bishop{}, b, officers(A.Rook{}, r, officers(A.Queen{}, q, start)))))

def reachable(source: M.Side, dest: M.Side) -> Bool:
  match source dest:
    case M.Army{q, r, b, n, p} M.Army{x, y, z, k, left}:
      spent = (left + Nat.sub(x, q) + Nat.sub(y, r) + Nat.sub(z, b) + Nat.sub(k, n) : Nat)
      Nat.is_le(spent, p)

def reversed(root: M.Class, a: M.Side, b: M.Side) -> Bool:
  match root:
    case M.Versus{x, y}: reachable(x, b) && reachable(y, a)

def opponents(+a: M.Side, bs: List<&2, M.Side>, +root: M.Class, tail: Classes) -> Classes:
  match bs:
    case Nil{}: tail
    case +b <> rest:
      +swap = Cmp.is_lt(M.order(a, b))
      +c = M.orient(swap, a, b)
      skip = (swap && reversed(root, a, b)) || Nat.is_eq(M.piece_count(c), 2n) || A.same(c, root)
      List.filter.put(M.Class, c, opponents(a, rest, root, tail), Bool.not(skip))

def pairs(xs: List<&2, M.Side>, +ys: List<&2, M.Side>, +root: M.Class) -> Classes:
  match xs:
    case Nil{}: []
    case a <> rest: opponents(a, ys, root, pairs(rest, ys, root))

# Captures reduce size. Same-size promotions always reduce the pawn count.
def precedes(left: M.Class, right: M.Class) -> Bool:
  +a = {left : M.Class}
  +b = {right : M.Class}
  Cmp.is_le(M.then_cmp(Nat.cmp(M.piece_count(a), M.piece_count(b)), Nat.cmp(pawns(a), pawns(b))))

def ordered(root: M.Class) -> Classes:
  match root:
    case M.Versus{+a, +b}:
      List.sort(~M.Class, ~precedes, pairs(armies(a), armies(b), M.Versus{a, b}))

def dependencies(c: M.Class) -> Classes: ordered(M.canonical(c))

def Layouts() -> Data: List<&2, I.Pawns>

def colors(c: M.Class, +first_white: Bool) -> List<&2, Bool>:
  match c:
    case M.Versus{M.Army{_, _, _, _, p}, M.Army{_, _, _, _, q}}:
      List.append(&2, Bool, List.replicate(Bool, p, first_white), List.replicate(Bool, q, Bool.not(first_white)))

# Add an identical pawn only above the squares already chosen for its color.
# Opposing pawns may use any unoccupied square.
def available(+id: U32, ps: I.Pawns) -> Bool:
  match ps:
    case Nil{}: True{}
    case +p <> rest:
      U32.is_ne(I.square(p), I.square(id)) &&
        (Bool.xor(I.white(p), I.white(id)) || U32.is_lt(p, id)) && available(id, rest)

# At each pawn, visit only ranks that allow the remaining pawns to supply
# the outstanding distance. A stack frame holds at most 48 candidate squares.
type Choice is Data:
  Pick{pawn: U32, remaining: Nat}

def Choices() -> Data: List<&2, Choice>

def file_choices(n: Nat, +base: U32, +remaining: Nat, +placed: I.Pawns, tail: Choices) -> Choices:
  match n:
    case 0n: tail
    case 1n++j:
      +id = U32.or(base, U32.from_nat(j))
      List.filter.put(Choice, Pick{id, remaining}, file_choices(j, base, remaining, placed, tail), available(id, placed))

def rank_choices(n: Nat, +distance: Nat, +left: Nat, +white: Bool, +placed: I.Pawns) -> Choices:
  match n:
    case 0n: []
    case 1n+j:
      base = Pawn.pawn_id(white, Small.square(white, U32.from_nat(distance), 0))
      file_choices(8n, base, Nat.sub(left, distance), placed, rank_choices(j, 1n+distance, left, white, placed))

def choices(colors: List<&2, Bool>, +left: Nat, placed: I.Pawns) -> Choices:
  match colors:
    case Nil{}: []
    case w <> more:
      +n = List.length(&2, Bool, more)
      +lo = Nat.max(1n, Nat.sub(left, Nat.mul(n, 6n)))
      hi = Nat.min(6n, Nat.sub(left, n))
      rank_choices(Nat.sub(1n+hi, lo), lo, left, w, placed)

# Emit each placement immediately. This traversal only retains the path
# under construction, including for four pawns of each color.
def walk(~S: Data, ~Ctx: Data, ~emit: Ctx -> I.Pawns -> S -> S,
         colors: List<&2, Bool>, options: Choices, +placed: I.Pawns, +ctx: Ctx, acc: S) -> S:
  match colors:
    case Nil{}: emit(ctx, placed, acc)
    case +w <> +rest:
      match options:
        case Nil{}: acc
        case Pick{+id, left} <> tail:
          +next = {id <> placed : I.Pawns}
          acc = walk(~S, ~Ctx, ~emit, rest, choices(rest, left, next), next, ctx, acc)
          walk(~S, ~Ctx, ~emit, w <> rest, tail, placed, ctx, acc)

# Each pawn contributes one to six ranks. With no pawns there is one
# placement at distance zero.
def distance_count(n: Nat) -> Nat: 1n+Nat.mul(n, 5n)

def collect(u: Unit, ps: I.Pawns, ls: Layouts) -> Layouts: ps <> ls

def distances(n: Nat, +total: Nat, +ws: List<&2, Bool>) -> Layouts:
  match n:
    case 0n: []
    case 1n+j: walk(~Layouts, ~Unit, ~collect, ws, choices(ws, total, []), [], Unit{}, distances(j, 1n+total, ws))

def layouts(+ws: List<&2, Bool>) -> Layouts:
  +n = List.length(&2, Bool, ws)
  distances(distance_count(n), n, ws)
