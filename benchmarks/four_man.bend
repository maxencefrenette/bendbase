import Base
import ./three_man.bend as Three
import ../src/table_layout.bend as Plane
import ../src/wave_geometry.bend as Geo
import ../src/wave_index.bend as Wave
import ../src/four_man_index.bend as FourI
import ../src/wave_map.bend as Map
import ../src/wave_page.bend as Slab
import ../laws/laws.bend as L
import ../src/four_man_set.bend as Set
import ../src/four_man_table.bend as Four
import ../src/four_man_material.bend as A
import ../src/pawn_cache.bend as B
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

# Count the logical positions without walking the same reflected page
# repeatedly. Each king pair represents eight boards, or four when both
# kings lie on the diagonal. Only sorted identical officers occupy slots.
def clip_words(n: U32, bits: U32) -> U32:
  match n:
    case 0: bits
    case 8: 0
    case v: U32.and(bits,U32.shln(4294967295,U32.to_nat(U32.shln(v,2n))))

def sorted(on: Bool, +i: U32, bits: U32) -> U32:
  match on:
    case False{}: bits
    case True{}:
      +x = U32.inc(U32.shrn(i,3n))
      +y = U32.shln(U32.and(i,7),3n)
      clip_words(U32.min(8,U32.sub(U32.max(x,y),y)),bits)

def row(n: Nat, +base: U32, +sort: Bool, +units: U32, +page: Slab.Page, totals: Counts) -> Counts:
  match n:
    case 0n: totals
    case 1n++j:
      +i = U32.from_nat(j)
      bits = Slab.word(Slab.Pair{},page,U32.or(base,i))
      row(j,base,sort,units,page,add(totals,word(sorted(sort,i,bits),units)))

def diagonal(+k: U32) -> Bool: U32.is_eq(Geo.rank(k),Geo.file(k))

def cluster(active: Bool, +a: U32, +b: U32, sort: Bool, page: Slab.Page, totals: Counts) -> Counts:
  match active:
    case False{}: totals
    case True{}:
      units = Geo.choose(diagonal(a) && diagonal(b),64,128)
      row(512n,U32.shln(Wave.group(a,b),9n),sort,units,page,totals)

def kings(n: Nat, +sort: Bool, +page: Slab.Page, totals: Counts) -> Counts:
  match n:
    case 0n: totals
    case 1n++j:
      +a = U32.shrn(U32.from_nat(j),6n)
      +b = U32.and(U32.from_nat(j),63)
      kings(j,sort,page,cluster(Wave.direct(a,b) && Geo.far(a,b),a,b,sort,page,totals))

def pages(n: Nat, +start: U32, +size: Slab.Size, +page: Slab.Page, totals: Counts) -> Counts:
  match n:
    case 0n: totals
    case 1n++j:
      +i = U32.add(start,U32.from_nat(j))
      pages(j,start,size,page,add(totals,word(Slab.word(size,page,i),16)))

def pad(slots: U32, c: Counts) -> Counts:
  WDL{+w,_,+l} = c
  WDL{w,Nat.sub(U32.to_nat(slots),Nat.add(w,l)),l}

# Horizontal reflection shares all the ordinary rows, and selects
# the corresponding set of four castling rows from the diagonal.
def rook_rows(n: Nat, +across: Bool, +page: Slab.Page, sums: Counts) -> Counts:
  match n:
    case 0n: sums
    case 1n++j:
      +row = U32.from_nat(j)
      +tag = U32.shrn(row,6n)
      +same = U32.is_eq(tag,U32.and(row,63))
      +keep = Bool.not(same) || Map.right(tag)
      +r = U32.xor(row,Geo.choose(across && same,2080,0))
      rook_rows(j,across,page,pages(U32.to_nat(Geo.choose(keep,8,0)),U32.shln(r,3n),Slab.Mobile{},page,sums))

def slab(+slots: U32, s: Map.Scheme, +page: Slab.Page) -> Counts:
  match s:
    case Map.Pawns{size}: pages(U32.to_nat(U32.shrn(slots,4n)),0,size,page,WDL{0n,0n,0n})
    case Map.RookPawn{across}: pad(slots,rook_rows(4096n,across,page,WDL{0n,0n,0n}))
    case Map.Officers{pair,_}:
      +ordinary = kings(2048n,FourI.ordered_pair(pair),page,WDL{0n,0n,0n})
      pad(slots,pages(15360n,237568,Slab.Pair{},page,ordinary))

def count(t: T.Table, +slots: U32) -> Counts:
  match t:
    case T.Slab{_,_,_,s,m}: slab(slots,s,m)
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
  Built{logical: Coverage, reflected: Coverage, counts: Counts, lower: Three.Build}

def join(a: Census, b: Census) -> Census:
  match a b:
    case Built{i, j, k, l} Built{x, y, z, t}: Built{combine(i, x), combine(j, y), add(k, z), Three.join(l, t)}

# Check the lower tables from this same directory. Generating a
# separate book here would hide omissions in the full build.
def lower(c: Three.Build) -> Census:
  Built{Tables{0n, 0n, 0n}, Tables{0n, 0n, 0n}, WDL{0n, 0n, 0n}, c}

def shared(t: Four.Tables) -> Nat:
  match t:
    case Four.Shared{_}: 1n
    case _: 0n

# An officer and a pawn always have two distinct color orientations.
# Both directory entries refer to the same table. Count its scores once
# through the reflected entry and include both orientations. Count both
# directories separately, including the en-passant cases for two pawns.
def mixed(reflected: Nat, w: Nat, t: T.Table) -> Counts:
  match reflected:
    case 0n: WDL{0n,0n,0n}
    case 1n+_:
      +c = count(t,U32.shln(1,w))
      add(c,c)

def plane(s: Plane.Layout, ep: U32, +refl: Nat, w: Nat, t: T.Table) -> Census:
  match s ep:
    case Plane.Layout{_, Plane.FixedPawns{I.Solo{_, _}}} _: lower(Three.plane(w, ep, t))
    case Plane.Layout{_, Plane.FixedPawns{I.WithPiece{_,_,_,_}}} 64:
      Built{Tables{0n, 1n, 0n}, Tables{0n, refl, 0n}, mixed(refl, w, t), Three.empty()}
    case _ 64: Built{Tables{0n, 1n, 0n}, Tables{0n, refl, 0n}, count(t, U32.shln(1, w)), Three.empty()}
    case _ _: Built{Tables{0n, 0n, 1n}, Tables{0n, 0n, refl}, count(t, U32.shln(1, w)), Three.empty()}

def census(b: B.Book) -> Census:
  match b:
    case B.Empty{}: lower(Three.empty())
    case B.Leaf{B.Single{_}}: lower(Three.census(b))
    case B.Leaf{B.Pair{w, _, +t}}: Built{Tables{1n, 0n, 0n}, Tables{shared(t), 0n, 0n}, owners(t, U32.shln(1, w)), Three.empty()}
    case B.Leaf{B.Slice{w, s, ep, t}}: plane(s, ep, 0n, w, t)
    case B.Leaf{B.ReflectedSlice{w, s, ep, t}}: plane(s, ep, 1n, w, t)
    case B.Branch{a, b}:
      left right = census(a) census(b)
      join(left, right)

def report(c: Census) -> String:
  match c:
    case Built{Tables{i, j, k}, Tables{x, y, z}, WDL{+w, +d, +l}, small}:
      Three.report(small) ++ "\n" ++
        Nat.show(i) ++ " officer pairs, " ++ Nat.show(j) ++ " ordinary pawn planes, " ++ Nat.show(k) ++ " en-passant planes\n" ++
        "Reused " ++ Nat.show(x) ++ " officer orientations, " ++ Nat.show(y) ++ " ordinary pawn planes, " ++ Nat.show(z) ++ " en-passant planes\n" ++
        Nat.show(Nat.add(w, Nat.add(d, l))) ++ " logical WDL slots (" ++ Nat.show(w) ++ " wins, " ++ Nat.show(d) ++ " draws, " ++ Nat.show(l) ++ " losses)"

# Four equal split officer pairs already have a single orientation. There
# are 48 self-reflected opposing pawn placements, with 16 en-passant planes.
def complete(+c: Census) -> Bool:
  match c:
    case Built{Tables{i, j, k}, Tables{x, y, z}, WDL{w, d, l}, small}:
      Three.complete(small) && Nat.is_eq(i, 20n) && Nat.is_eq(j, 5280n) && Nat.is_eq(k, 1632n) &&
        Nat.is_eq(x, 16n) && Nat.is_eq(y, 2616n) && Nat.is_eq(z, 808n) &&
        Nat.is_eq(w, 357900684n) && Nat.is_eq(d, 993783350n) && Nat.is_eq(l, 375320638n)

def finish(+c: Census, ok: Bool) -> IO(Unit):
  match ok:
    case True{}: IO.print(report(c))
    case False{}: IO.bind(Unit, Unit, IO.print_err("Incomplete four-man benchmark. " ++ report(c)), u => IO.exit(1))

def totals(+c: Census) -> IO(Unit): finish(c, complete(c))

def main() -> IO(Unit):
  totals(census(Set.generate()))
