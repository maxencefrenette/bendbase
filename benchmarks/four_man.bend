import Base
import ../src/officer_atlas.bend as Atlas
import ../laws/laws.bend as L
import ../src/four_man_set.bend as Set
import ../src/four_man_table.bend as Four
import ../src/four_man_material.bend as A
import ../src/pawn_schedule.bend as Plan
import ../src/pawn_table.bend as Pawn
import ../src/three_man_set.bend as Three
import ../src/pawn_cache.bend as B
import ../src/table_layout.bend as Plane
import ../src/pawn_index.bend as I
import ../src/wdl_trie.bend as T

# Each plane fits a word. Fold into Nat after each plane so the whole-set
# census can exceed 32 bits.
type Counts is Data:
  WDL{wins: Nat, draws: Nat, losses: Nat}

def add(a: Counts, b: Counts) -> Counts:
  match a b:
    case WDL{x, y, z} WDL{i, j, k}: WDL{Nat.add(x, i), Nat.add(y, j), Nat.add(z, k)}

def values(v: L.WDL, n: Nat) -> Counts:
  match v:
    case L.Win{}: WDL{n, 0n, 0n}
    case L.Draw{}: WDL{0n, n, 0n}
    case L.Loss{}: WDL{0n, 0n, n}

# A full packed word holds sixteen two-bit codes. The low and high bits
# identify wins and losses directly, including the decoder's draw default.
def word(+bits: U32, slots: U32) -> Counts:
  +lo = U32.and(bits, 1431655765)
  +hi = U32.and(U32.shr(bits), 1431655765)
  +units = U32.to_nat(U32.shrn(slots, 4n))
  +wins = U32.popcount(U32.and(lo, U32.not(hi)))
  +losses = U32.popcount(U32.and(hi, U32.not(lo)))
  WDL{Nat.mul(units, wins), Nat.mul(units, Nat.sub(16n, Nat.add(wins, losses))), Nat.mul(units, losses)}

def packed(n: Nat, +bits: U32, slots: U32) -> Counts:
  match n:
    case 0n: values(T.score(bits), U32.to_nat(slots))
    case 1n++j:
      +half = U32.shr(slots)
      add(packed(j, bits, half), packed(j, T.section(True{}, j, bits), half))

def count(t: T.Table, +slots: U32) -> Counts:
  match t:
    case T.Packed{3n, c}: word(c, slots)
    case T.Packed{j, c}: packed(1n+j, c, slots)
    case T.Uniform{v}: values(v, U32.to_nat(slots))
    case T.Quad{a, b, c, d}:
      +quarter = U32.shr(U32.shr(slots))
      add(add(count(a, quarter), count(b, quarter)), add(count(c, quarter), count(d, quarter)))
    case T.Fork{l, r}:
      +half = U32.shr(slots)
      add(count(l, half), count(r, half))

def owners(t: Four.Tables, +slots: U32) -> Counts:
  match t:
    case Four.WhiteFirst{w}: count(w, slots)
    case Four.Shared{t}:
      +c = count(t, slots)
      add(c, c)
    case Four.Both{w, b}: add(count(w, slots), count(b, slots))

type Coverage is Data:
  Tables{officers: Nat, ordinary: Nat, en_passant: Nat}

def combine(a: Coverage, b: Coverage) -> Coverage:
  match a b:
    case Tables{x, y, z} Tables{i, j, k}: Tables{Nat.add(x, i), Nat.add(y, j), Nat.add(z, k)}

type Census is Data:
  Built{logical: Coverage, reflected: Coverage, counts: Counts}

def join(a: Census, b: Census) -> Census:
  match a b:
    case Built{i, j, k} Built{x, y, z}: Built{combine(i, x), combine(j, y), add(k, z)}

def empty() -> Census: Built{Tables{0n, 0n, 0n}, Tables{0n, 0n, 0n}, WDL{0n, 0n, 0n}}

def shared(t: Four.Tables) -> Nat:
  match t:
    case Four.Shared{_}: 1n
    case _: 0n

def plane(s: Plane.Layout, ep: U32, refl: Nat, w: Nat, t: T.Table) -> Census:
  match s ep:
    case Plane.Layout{_, Plane.FixedPawns{I.Solo{_, _}}} _: empty()
    case _ 64: Built{Tables{0n, 1n, 0n}, Tables{0n, refl, 0n}, count(t, U32.shln(1, w))}
    case _ _: Built{Tables{0n, 0n, 1n}, Tables{0n, 0n, refl}, count(t, U32.shln(1, w))}

def census(b: B.Book) -> Census:
  match b:
    case B.Empty{}: empty()
    case B.Leaf{B.Single{_}}: empty()
    case B.Leaf{B.Pair{w, _, +t}}: Built{Tables{1n, 0n, 0n}, Tables{shared(t), 0n, 0n}, owners(t, U32.shln(1, w))}
    case B.Leaf{B.Slice{w, s, ep, t}}: plane(s, ep, 0n, w, t)
    case B.Leaf{B.ReflectedSlice{w, s, ep, t}}: plane(s, ep, 1n, w, t)
    case B.Branch{a, b}:
      left right = census(a) census(b)
      join(left, right)

def report(c: Census) -> String:
  match c:
    case Built{Tables{i, j, k}, Tables{x, y, z}, WDL{+w, +d, +l}}:
      Nat.show(i) ++ " officer pairs, " ++ Nat.show(j) ++ " ordinary pawn planes, " ++ Nat.show(k) ++ " en-passant planes\n" ++
        "Reused " ++ Nat.show(x) ++ " officer orientations, " ++ Nat.show(y) ++ " ordinary pawn planes, " ++ Nat.show(z) ++ " en-passant planes\n" ++
        Nat.show(Nat.add(w, Nat.add(d, l))) ++ " logical WDL slots (" ++ Nat.show(w) ++ " wins, " ++ Nat.show(d) ++ " draws, " ++ Nat.show(l) ++ " losses)"

# Four equal split officer pairs already have a single orientation. There
# are 48 self-reflected opposing pawn placements, with 16 en-passant planes.
def complete(+c: Census) -> Bool:
  match c:
    case Built{Tables{i, j, k}, Tables{x, y, z}, WDL{w, d, l}}:
      Nat.is_eq(i, 20n) && Nat.is_eq(j, 5280n) && Nat.is_eq(k, 1632n) &&
        Nat.is_eq(x, 16n) && Nat.is_eq(y, 2616n) && Nat.is_eq(z, 808n) &&
        Nat.is_eq(Nat.add(w, Nat.add(d, l)), 1727004672n)

def finish(+c: Census, ok: Bool) -> IO(Unit):
  match ok:
    case True{}: IO.print(report(c))
    case False{}: IO.bind(Unit, Unit, IO.print_err("Incomplete four-man benchmark. " ++ report(c)), u => IO.exit(1))

def totals(+c: Census) -> IO(Unit): finish(c, complete(c))

def piece(p: A.Piece) -> String:
  match p:
    case A.Queen{}: "Q"
    case A.Rook{}: "R"
    case A.Bishop{}: "B"
    case A.Knight{}: "N"

def name(p: A.Pairing) -> String:
  match p:
    case A.Together{a, b}: "K" ++ piece(a) ++ piece(b) ++ "vK"
    case A.Apart{a, b}: "K" ++ piece(a) ++ "vK" ++ piece(b)

def group(g: Plan.Group) -> String:
  match g:
    case Plan.Lone{}: "KPvK"
    case Plan.WithOfficer{True{}, x}: "K" ++ piece(x) ++ "PvK"
    case Plan.WithOfficer{False{}, x}: "K" ++ piece(x) ++ "vKP"
    case Plan.WithPawns{True{}}: "KPPvK"
    case Plan.WithPawns{False{}}: "KPvKP"

def progress(start: Nat, action: String) -> IO(Unit):
  IO.bind(Nat, Unit, IO.now(), now => IO.print_err("[" ++ Nat.show(Nat.sub(now, start)) ++ " ms] " ++ action))

def pawns(xs: List<&2, Plan.Group>, b: B.Book, +start: Nat) -> IO(Unit):
  match xs:
    case Nil{}:
      IO.bind(Unit, Unit, progress(start, "Counting WDL slots"), u =>
        IO.bind(Unit, Unit, totals(census(b)), v => progress(start, "Completed four-man set")))
    case +g <> rest:
      IO.bind(Unit, Unit, progress(start, "Generating " ++ group(g)), u => pawns(rest, Set.groups([g], b), start))

def pairs(+checks: Atlas.Checks, xs: List<&2, A.Pairing>, done: List<&2, Plan.Group>, +base: B.Book, b: B.Book, +start: Nat) -> IO(Unit):
  match xs:
    case Nil{}: pawns(done, b, start)
    case +p <> rest:
      IO.bind(Unit, Unit, progress(start, "Generating " ++ name(p)), u => pairs(checks, rest, done, base, Pawn.batch(checks, [p], 25n, base, b), start))

def run(+base: B.Book, +start: Nat) -> IO(Unit):
  +xs = Plan.officers()
  IO.bind(Unit, Unit, progress(start, "Preparing pawnless symmetries"), u =>
    pairs(Atlas.prepare(25n), Set.officers(xs), Set.pawn_groups(xs), base, base, start))

def main() -> IO(Unit):
  IO.bind(Nat, Unit, IO.now(), +start => IO.bind(Unit, Unit, progress(start, "Generating three-man dependencies"), u => run(Three.generate(), start)))
