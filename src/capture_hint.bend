import Base
import ./sparse_attacks.bend as Attacks
import ../laws/move_rules.bend as C
import ./four_man_material.bend as M
import ./four_man_index.bend as I

# These are guesses about which capture might win immediately. The
# single-move checker still tests the actual board, blockers and pins.
def king(white: Bool, raw: U32) -> U32:
  match white:
    case True{}: I.square(raw, 1n)
    case False{}: I.square(raw, 7n)

def attempt(on: Bool, a: U32, b: U32) -> Maybe<&2, C.Move>:
  match on:
    case False{}: None{}
    case True{}: Some{C.Step{a, b, 0}}

def target(close: Bool, w: Bool, king_at: U32, +a: U32, +b: U32, kind: C.KindOfMan) -> Maybe<&2, C.Move>:
  match close:
    case True{}: Some{C.Step{king_at, b, 0}}
    case False{}: attempt(Attacks.attack([], w, kind, a, b), a, b)

def major(+w: Bool, +king_at: U32, a: U32, +b: U32, x: M.Piece) -> Maybe<&2, C.Move>:
  match x:
    case M.Queen{}: target(Attacks.attack([], w, C.King{}, king_at, b), w, king_at, a, b, C.Queen{})
    case M.Rook{}: target(Attacks.attack([], w, C.King{}, king_at, b), w, king_at, a, b, C.Rook{})
    case _: None{}
