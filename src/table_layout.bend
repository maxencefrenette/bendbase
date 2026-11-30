import Base
import ../laws/move_rules.bend as C
import ./pawn_index.bend as Pawns
import ./five_man_index.bend as Five
import ./three_man_index.bend as Index
import ./material_weight.bend as W
import ./pawn_value.bend as V

# Every quiet successor of an ordinary position stays in the same layout.
type Layout is Data:
  FixedPawns{pawns: Pawns.Layout}
  FiveMan{groups: Five.Groups, pawns: Five.Pawns}

def extras(layout: Layout, b: C.Board, k: U32) -> C.Board:
  match layout:
    case FixedPawns{s}: Pawns.extras(s, b, k)
    case FiveMan{gs, ps}: Five.extras(gs, ps, b, k)

def position(layout: Layout, +k: U32, ep: U32, h: Nat) -> C.Position:
  C.Pos{extras(layout, Pawns.kings(k), k), Index.bit(k, 1), 0, ep, h}

def key(layout: Layout, p: C.Position) -> U32:
  match layout:
    case FixedPawns{_}: Pawns.mobile(p)
    case FiveMan{gs, _}: Five.key(gs, p)

def distinct(layout: Layout, k: U32) -> Bool:
  match layout:
    case FixedPawns{s}: Pawns.distinct(s, k)
    case FiveMan{gs, ps}: Five.distinct(gs, ps, k)

def usable(layout: Layout, k: U32, p: C.Position) -> Bool:
  distinct(layout, k) && Bool.not(V.legacy(W.pieces(p)))

def enabled(+layout: Layout, +k: U32) -> Bool:
  usable(layout, k, position(layout, k, 64, 0n))
