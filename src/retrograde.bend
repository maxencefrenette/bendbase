import Base
import ../laws/laws.bend as L
import ./three_man_edges.bend as D
import ./clock_profile.bend as P

# Build reverse edges once. A loss proves a win for every predecessor.
# A predecessor loses when its last move is known to give the opponent a win.
# Processing whole distance layers makes the first win the shortest one.
type Work is Type:
  Work{parents: Array<List<&2, U32>>, remaining: Array<U32>, labels: Array<U32>, wave: List<&2, U32>}

def start(+bits: Nat) -> Work:
  Work{Array.new(List<&2, U32>, bits, []), Array.new(U32, bits, 0), Array.new(U32, bits, 0), []}

def linked(child: U32, parent: U32, fetched: Array<List<&2, U32>> & List<&2, U32>) -> Array<List<&2, U32>>:
  (ps, xs) = fetched
  Array.set(List<&2, U32>, ps, child, parent <> xs)

def link(parents: Array<List<&2, U32>>, +child: U32, parent: U32) -> Array<List<&2, U32>>:
  linked(child, parent, Array.get(List<&2, U32>, parents, child))

# The low twenty bits already identify an ordinary officer position. With one
# rook there is at most one possible nonzero mask for a given placement.
def slot(+k: U32) -> U32:
  U32.or(U32.and(k, 1048575), Bool.pick(U32, U32.is_ne(U32.and(k, 15728640), 0), 1048576, 0))

# Zero denotes an unresolved draw. At distance d, a win is 2*d+1 and a
# loss is 2*d+2. Seeds therefore begin at 1 and 2.
def label(+k: U32, v: U32, w: Work) -> Work:
  match w:
    case Work{p, c, a, xs}: Work{p, c, Array.set(U32, a, k, v), k <> xs}

def seed(+k: U32, +n: U32, win: Bool, w: Work) -> Work:
  match n win:
    case _ True{}: label(k, 1, w)
    case 0 False{}: label(k, 2, w)
    case _ False{}:
      Work{p, c, a, xs} = w
      Work{p, Array.set(U32, c, k, n), a, xs}

def links(xs: List<&2, D.Edge>, +k: U32, +n: U32, win: Bool, w: Work) -> Work:
  match xs:
    case Nil{}: seed(k, n, win, w)
    case D.Fixed{L.Loss{}} <> rest: links(rest, k, n, True{}, w)
    case D.Fixed{L.Win{}} <> rest: links(rest, k, n, win, w)
    case D.Indexed{i} <> rest:
      Work{ps, c, a, wave} = w
      links(rest, k, U32.inc(n), win, Work{link(ps, slot(i), k), c, a, wave})
    case _ <> rest: links(rest, k, U32.inc(n), win, w)

def vertex(k: U32, live: Bool, mate: Bool, xs: List<&2, D.Edge>, w: Work) -> Work:
  match live mate:
    case False{} False{}: w
    case False{} True{}: label(slot(k), 2, w)
    case True{} _: links(xs, slot(k), 0, False{}, w)

def last(+k: U32, code: U32, n: U32, w: Work) -> Work:
  match n:
    case 0: label(k, code, w)
    case _: w

def decrement(+k: U32, next: U32, p: Array<List<&2, U32>>, a: Array<U32>, xs: List<&2, U32>, fetched: Array<U32> & U32) -> Work:
  (c, n) = fetched
  +left = U32.sub(n, 1)
  last(k, next, left, Work{p, Array.set(U32, c, k, left), a, xs})

def visit(+k: U32, +next: U32, child_lost: Bool, old: U32, w: Work) -> Work:
  match child_lost old:
    case True{} 0: label(k, next, w)
    case False{} 0:
      Work{p, c, a, xs} = w
      decrement(k, next, p, a, xs, Array.get(U32, c, k))
    case _ _: w

def discovered(k: U32, next: U32, lost: Bool, p: Array<List<&2, U32>>, c: Array<U32>, wave: List<&2, U32>, fetched: Array<U32> & U32) -> Work:
  (a, old) = fetched
  visit(k, next, lost, old, Work{p, c, a, wave})

def parents(xs: List<&2, U32>, +next: U32, +child_lost: Bool, w: Work) -> Work:
  match xs:
    case Nil{}: w
    case +k <> rest:
      Work{p, c, a, wave} = w
      parents(rest, next, child_lost, discovered(k, next, child_lost, p, c, wave, Array.get(U32, a, k)))

def propagate(won: U32, lost: U32, c: Array<U32>, out: List<&2, U32>, entries: Array<U32> & U32, predecessors: Array<List<&2, U32>> & List<&2, U32>) -> Work:
  (a, code) = entries
  (p, ps) = predecessors
  +child_lost = U32.is_eq(U32.and(code, 1), 0)
  parents(ps, Bool.pick(U32, child_lost, won, lost), child_lost, Work{p, c, a, out})

def wave(xs: List<&2, U32>, +won: U32, +lost: U32, w: Work) -> Work:
  match xs:
    case Nil{}: w
    case +k <> rest:
      Work{p, c, a, out} = w
      wave(rest, won, lost, propagate(won, lost, c, out, Array.get(U32, a, k), Array.get(List<&2, U32>, p, k)))

def solve(fuel: Nat, +won: U32, w: Work) -> Array<U32>:
  match fuel w:
    case 0n Work{_, _, a, _}: a
    case 1n+_ Work{_, _, a, Nil{}}: a
    case 1n+n Work{p, c, a, k <> xs}:
      solve(n, (won + 2 : U32), wave(k <> xs, won, U32.inc(won), Work{p, c, a, []}))

def decode(+v: U32, win: Bool) -> P.Profile:
  match v win:
    case 0 _: P.Drawn{}
    case _ True{}: P.WinIn{U32.to_nat(U32.shr(U32.sub(v, 1)))}
    case _ False{}: P.LossIn{U32.to_nat(U32.shr(U32.sub(v, 2)))}

def decoded(fetched: Array<U32> & U32) -> Array<U32> & P.Profile:
  (a, +v) = fetched
  (a, decode(v, U32.is_ne(U32.and(v, 1), 0)))

def get(a: Array<U32>, k: U32) -> Array<U32> & P.Profile:
  decoded(Array.get(U32, a, slot(k)))
