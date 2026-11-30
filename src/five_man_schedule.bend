import Base
import ../laws/material.bend as M
import ../laws/move_rules.bend as C
import ./bare_board.bend as Bare
import ./four_man_material.bend as A
import ./material_family.bend as Family
import ./five_man_index.bend as I
import ./pawn_index.bend as Pawn
import ./pawn_schedule.bend as Small

def Classes() -> Data: List<&2, M.Class>

def pawns(c: M.Class) -> Nat:
  match c:
    case M.Versus{M.Army{_, _, _, _, p}, M.Army{_, _, _, _, q}}: Nat.add(p, q)

# A capture removes a man. A promotion replaces a pawn with an officer of
# the same color. Enumerate these choices before canonicalizing either army.
def promoted(xs: List<&2, A.Piece>, +w: Bool, +c: M.Class, tail: Classes) -> Classes:
  match xs:
    case Nil{}: tail
    case x <> rest: Family.put(w, A.Officer{x}, c) <> promoted(rest, w, c, tail)

def alternatives(+w: Bool, x: A.Partner, +c: M.Class, tail: Classes) -> Classes:
  match x:
    case A.Officer{p}: c <> Family.put(w, A.Officer{p}, c) <> tail
    case A.Pawn{}: c <> Family.put(w, A.Pawn{}, c) <> promoted(Small.officers(), w, c, tail)

def extend(+w: Bool, +x: A.Partner, cs: Classes) -> Classes:
  match cs:
    case Nil{}: []
    case c <> rest: alternatives(w, x, c, extend(w, x, rest))

def expand(r: Family.Removal, children: M.Class -> Classes) -> Classes:
  match r:
    case Family.Empty{}: [Bare.material()]
    case Family.Take{w, x, rest}: extend(w, x, children(rest))

def descendants(n: Nat, c: M.Class) -> Classes:
  match n:
    case 0n: [Bare.material()]
    case 1n+j: expand(Family.remove(c), descendants(j))

# Smaller tables precede their parents. At equal material size, a promoted
# class has fewer pawns and is solved first.
def insert_at(same: Bool, before: Bool, +c: M.Class, +a: M.Class, +rest: Classes, later: Unit -> Classes) -> Classes:
  match same before:
    case True{} _: a <> rest
    case False{} True{}: c <> a <> rest
    case False{} False{}: a <> later(Unit{})

def insert(+c: M.Class, cs: Classes) -> Classes:
  match cs:
    case Nil{}: [c]
    case +a <> +rest:
      cmp = M.then_cmp(Nat.cmp(M.piece_count(c), M.piece_count(a)), Nat.cmp(pawns(c), pawns(a)))
      insert_at(A.same(c, a), Cmp.is_lt(cmp), c, a, rest, u => insert(c, rest))

def include(skip: Bool, c: M.Class, acc: Classes) -> Classes:
  match skip:
    case True{}: acc
    case False{}: insert(c, acc)

def ordered(cs: Classes, +root: M.Class, acc: Classes) -> Classes:
  match cs:
    case Nil{}: acc
    case c <> rest:
      +a = M.canonical(c)
      ordered(rest, root, include(A.same(a, root) || Nat.is_eq(M.piece_count(a), 2n), a, acc))

def dependencies(+c: M.Class) -> Classes:
  ordered(descendants(Nat.sub(M.piece_count(c), 2n), c), M.canonical(c), [])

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

# Enumerate the pawn rank patterns once. Only expand their files
# when the sweep reaches the corresponding total distance to promotion.
type Pattern is Data:
  Ranks{distance: U32, bases: I.Pawns}

def Patterns() -> Data: List<&2, Pattern>

def six_ranks(n: Nat, +w: Bool, +total: U32, +bases: I.Pawns, tail: Patterns) -> Patterns:
  match n:
    case 0n: tail
    case 1n++j:
      +d = U32.inc(U32.from_nat(j))
      base = Pawn.pawn_id(w, Small.square(w, d, 0))
      Ranks{U32.add(total, d), base <> bases} <> six_ranks(j, w, total, bases, tail)

def add_ranks(+w: Bool, ps: Patterns) -> Patterns:
  match ps:
    case Nil{}: []
    case Ranks{d, bs} <> rest: six_ranks(6n, w, d, bs, add_ranks(w, rest))

def patterns(ws: List<&2, Bool>) -> Patterns:
  match ws:
    case Nil{}: [Ranks{0, []}]
    case w <> rest: add_ranks(w, patterns(rest))

def files(n: Nat, +base: U32, +ps: I.Pawns, tail: Layouts) -> Layouts:
  match n:
    case 0n: tail
    case 1n++j:
      +id = U32.or(base, U32.from_nat(j))
      List.filter.put(I.Pawns, id <> ps, files(j, base, ps, tail), available(id, ps))

def add_files(+base: U32, layouts: Layouts, tail: Layouts) -> Layouts:
  match layouts:
    case Nil{}: tail
    case ps <> rest: files(8n, base, ps, add_files(base, rest, tail))

def placements(bases: I.Pawns, tail: Layouts) -> Layouts:
  match bases:
    case Nil{}: [] <> tail
    case base <> rest: add_files(base, placements(rest, []), tail)

def at_distance(on: Bool, bases: I.Pawns, tail: Layouts) -> Layouts:
  match on:
    case True{}: placements(bases, tail)
    case False{}: tail

def layer(ps: Patterns, +total: U32, tail: Layouts) -> Layouts:
  match ps:
    case Nil{}: tail
    case Ranks{d, bs} <> rest: at_distance(U32.is_eq(d, total), bs, layer(rest, total, tail))

# Each pawn can be one to six ranks from promotion. With no pawns, there
# is a single plane at distance zero.
def distance_count(n: Nat) -> Nat: 1n+Nat.mul(n, 5n)

def distances(n: Nat, +total: U32, +ps: Patterns) -> Layouts:
  match n:
    case 0n: []
    case 1n+j: layer(ps, total, distances(j, U32.inc(total), ps))

def layouts(+ws: List<&2, Bool>) -> Layouts:
  +n = List.length(&2, Bool, ws)
  distances(distance_count(n), U32.from_nat(n), patterns(ws))
