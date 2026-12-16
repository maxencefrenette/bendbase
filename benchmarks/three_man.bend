import Base
import ../src/wave_map.bend as Map
import ../src/wave_page.bend as Slab
import ../src/wave_single_index.bend as Index
import ../laws/laws.bend as L
import ../src/three_man_set.bend as Tables
import ../src/pawn_cache.bend as B
import ../src/three_man_layers.bend as T
import ../src/wdl_trie.bend as W

# Count each in-memory WDL, expanding uniform pawn subtrees by their width.
type Counts is Data:
  WDL{wins: U32, draws: U32, losses: U32}

def add(a: Counts, b: Counts) -> Counts:
  match a b:
    case WDL{x, y, z} WDL{i, j, k}: WDL{(x + i : U32), (y + j : U32), (z + k : U32)}

def values(v: L.WDL, n: U32) -> Counts:
  match v:
    case L.Win{}: WDL{n, 0, 0}
    case L.Draw{}: WDL{0, n, 0}
    case L.Loss{}: WDL{0, 0, n}

# Color reflection gives two logical positions per occupied slot.
def pair(code: U32) -> Counts:
  match code:
    case 3: WDL{0,0,0}
    case other: values(Slab.score(other),2)

def word(n: Nat, +x: U32, done: Counts) -> Counts:
  match n:
    case 0n: done
    case 1n+j: word(j,U32.shrn(x,2n),add(done,pair(U32.and(x,3))))

def page(n: Nat, +t: Slab.Page, done: Counts) -> Counts:
  match n:
    case 0n: done
    case 1n++j: page(j,t,word(16n,Slab.word(Slab.Mobile{},t,U32.from_nat(j)),done))

def officer(t: T.Table) -> Counts:
  match t:
    case T.Compact{_,_,Index.Scores{t}}: page(32768n,t,WDL{0,0,0})
    case T.Compact{_,_,Index.Layer{_,_}}: WDL{0,0,0}
    case T.EmptyTable{}: WDL{0, 0, 0}
    case T.Leaf{T.Row{_, v}}: values(v, 1)
    case T.Branch{a, b}: add(officer(a), officer(b))

def packed(n: Nat, +bits: U32, slots: U32) -> Counts:
  match n:
    case 0n: values(W.score(bits), slots)
    case 1n++j:
      +half = U32.shr(slots)
      add(packed(j, bits, half), packed(j, W.section(True{}, j, bits), half))

def slab(n: Nat, +s: Map.Scheme, +page: Slab.Page, counts: Counts) -> Counts:
  match n:
    case 0n: counts
    case 1n++j: slab(j,s,page,add(counts,values(Map.score(s,page,U32.from_nat(j)),1)))

def pawn(t: W.Table, +slots: U32) -> Counts:
  match t:
    case W.Slab{_,_,_,s,m}: slab(U32.to_nat(slots),s,m,WDL{0,0,0})
    case W.Packed{j, c}: packed(1n+j, c, slots)
    case W.Uniform{v}: values(v, slots)
    case W.Quad{a, b, c, d}:
      +quarter = U32.shr(U32.shr(slots))
      add(add(pawn(a, quarter), pawn(b, quarter)), add(pawn(c, quarter), pawn(d, quarter)))
    case W.Fork{a, b}:
      +half = U32.shr(slots)
      add(pawn(a, half), pawn(b, half))

type Build is Data:
  Build{officers: U32, pawn_planes: U32, ep_planes: U32, counts: Counts}

def join(a: Build, b: Build) -> Build:
  match a b:
    case Build{i, j, k, l} Build{x, y, z, r}: Build{(i + x : U32), (j + y : U32), (k + z : U32), add(l, r)}

def empty() -> Build: Build{0, 0, 0, WDL{0, 0, 0}}

def plane(w: Nat, ep: U32, t: W.Table) -> Build:
  match ep:
    case 64: Build{0, 1, 0, pawn(t, U32.shln(1, w))}
    case _: Build{0, 0, 1, pawn(t, U32.shln(1, w))}

def census(b: B.Book) -> Build:
  match b:
    case B.Empty{}: empty()
    case B.Leaf{B.Single{t}}: Build{1, 0, 0, officer(t)}
    case B.Leaf{B.Slice{w, _, ep, t}}: plane(w, ep, t)
    case B.Leaf{B.ReflectedSlice{w, _, ep, t}}: plane(w, ep, t)
    case B.Leaf{B.Pair{_, _, _}}: empty()
    case B.Branch{a, b}: join(census(a), census(b))

def report(b: Build) -> String:
  match b:
    case Build{tables, planes, ep, WDL{+wins, +draws, +losses}}:
      U32.show(tables) ++ " officer tables, " ++ U32.show(planes) ++ " pawn planes, " ++ U32.show(ep) ++ " en-passant planes\n" ++
        U32.show((wins + draws + losses : U32)) ++ " WDL slots (" ++ U32.show(wins) ++ " wins, " ++ U32.show(draws) ++ " draws, " ++ U32.show(losses) ++ " losses)"

def complete(b: Build) -> Bool:
  match b:
    case Build{4, 96, 16, WDL{927162, 2190616, 1028612}}: True{}
    case _: False{}

def finish(b: Build, ok: Bool) -> IO(Unit):
  match ok:
    case True{}: IO.print(report(b))
    case False{}: IO.bind(Unit, Unit, IO.print_err("Incomplete three-man benchmark. " ++ report(b)), u => IO.exit(1))

def main() -> IO(Unit):
  +b = census(Tables.generate())
  finish(b, complete(b))
