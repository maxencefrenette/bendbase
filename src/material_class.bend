import Base
import ../laws/material.bend as Material
import ../laws/move_rules.bend as Chess

# The generator shares a material class between the two color assignments.
type Class is Data:
  Versus{first: Material.Army, second: Material.Army}

def piece_count(c: Class) -> Nat:
  match c:
    case Versus{a, b}: Material.piece_count(a, b)

def supported(c: Class) -> Bool:
  Material.supported_size(piece_count(c))

# Put the longer army first, breaking ties by piece counts in Q, R, B, N, P order.
def then_cmp(c: Cmp, later: Cmp) -> Cmp:
  match c:
    case EQ{}: later
    case x: x

def ranks(s: Material.Army) -> List<&2, Nat>:
  match s:
    case Material.Army{+p, +n, +b, +r, +q}: [(q + r + b + n + p : Nat), q, r, b, n, p]

def compare_ranks(xs: List<&2, Nat>, ys: List<&2, Nat>) -> Cmp:
  match xs ys:
    case Nil{} Nil{}: EQ{}
    case Nil{} _: LT{}
    case _ Nil{}: GT{}
    case x <> xt y <> yt: then_cmp(Nat.cmp(x, y), compare_ranks(xt, yt))

def order(a: Material.Army, b: Material.Army) -> Cmp:
  compare_ranks(ranks(a), ranks(b))

def orient(swap: Bool, a: Material.Army, b: Material.Army) -> Class:
  match swap:
    case True{}: Versus{b, a}
    case False{}: Versus{a, b}

def canonical(c: Class) -> Class:
  match c:
    case Versus{+a, +b}: orient(Cmp.is_lt(order(a, b)), a, b)

def armies(+board: Chess.Board) -> Class:
  white black = Material.army(board, True{}) Material.army(board, False{})
  Versus{white, black}

def class_of(board: Chess.Board) -> Class:
  canonical(armies(board))

def of_position(p: Chess.Position) -> Class:
  armies(Chess.board(p))
