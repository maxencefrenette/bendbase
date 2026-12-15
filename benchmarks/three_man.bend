import Base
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

def officer(t: T.Table) -> Counts:
  match t:
    case T.EmptyTable{}: WDL{0, 0, 0}
    case T.Leaf{T.Row{_, v}}: values(v, 1)
    case T.Branch{a, b}: add(officer(a), officer(b))

def packed(n: Nat, +bits: U32, slots: U32) -> Counts:
  match n:
    case 0n: values(W.score(bits), slots)
    case 1n++j:
      +half = U32.shr(slots)
      add(packed(j, bits, half), packed(j, W.section(True{}, j, bits), half))

def pawn(t: W.Table, +slots: U32) -> Counts:
  match t:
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

def census(b: B.Book) -> Build:
  match b:
    case B.Empty{}: Build{0, 0, 0, WDL{0, 0, 0}}
    case B.Leaf{B.Single{t}}: Build{1, 0, 0, officer(t)}
    case B.Leaf{B.Slice{w, _, 64, t}}: Build{0, 1, 0, pawn(t, U32.shln(1, w))}
    case B.Leaf{B.Slice{w, _, _, t}}: Build{0, 0, 1, pawn(t, U32.shln(1, w))}
    case B.Leaf{B.ReflectedSlice{w, _, 64, t}}: Build{0, 1, 0, pawn(t, U32.shln(1, w))}
    case B.Leaf{B.ReflectedSlice{w, _, _, t}}: Build{0, 0, 1, pawn(t, U32.shln(1, w))}
    case B.Leaf{B.Pair{_, _, _}}: Build{0, 0, 0, WDL{0, 0, 0}}
    case B.Branch{a, b}: join(census(a), census(b))

def report(b: Build) -> String:
  match b:
    case Build{tables, planes, ep, WDL{+wins, +draws, +losses}}:
      U32.show(tables) ++ " officer tables, " ++ U32.show(planes) ++ " pawn planes, " ++ U32.show(ep) ++ " en-passant planes\n" ++
        U32.show((wins + draws + losses : U32)) ++ " WDL slots (" ++ U32.show(wins) ++ " wins, " ++ U32.show(draws) ++ " draws, " ++ U32.show(losses) ++ " losses)"

def finish(+b: Build) -> IO(Unit):
  match b:
    case Build{4, 96, 16, _}: IO.print(report(b))
    case _: IO.bind(Unit, Unit, IO.print_err("Incomplete three-man benchmark. " ++ report(b)), u => IO.exit(1))

def main() -> IO(Unit):
  finish(census(Tables.generate()))
