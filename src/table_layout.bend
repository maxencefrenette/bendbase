import Base
import ../laws/move_rules.bend as C
import ./pawn_index.bend as Pawns
import ./five_man_index.bend as Material
import ./three_man_index.bend as Index
import ./material_weight.bend as W
import ./pawn_value.bend as V

# Every quiet successor of an ordinary position stays in the same layout.
type Layout is Data:
  FixedPawns{pawns: Pawns.Layout}
  Grouped{groups: Material.Groups, pawns: Material.Pawns}

def extras(layout: Layout, b: C.Board, k: Nat) -> C.Board:
  match layout:
    case FixedPawns{s}: Pawns.extras(s, b, U32.from_nat(k))
    case Grouped{gs, ps}: Material.extras(gs, ps, b, k)

def position(layout: Layout, +k: Nat, ep: U32, h: Nat) -> C.Position:
  C.Pos{extras(layout, Pawns.kings(U32.from_nat(k)), k), Index.bit(U32.from_nat(k), 1), 0, ep, h}

def key(layout: Layout, p: C.Position) -> Nat:
  match layout:
    case FixedPawns{_}: U32.to_nat(Pawns.mobile(p))
    case Grouped{gs, _}: Material.key(gs, p)

def distinct(layout: Layout, k: Nat) -> Bool:
  match layout:
    case FixedPawns{s}: Pawns.distinct(s, U32.from_nat(k))
    case Grouped{gs, ps}: Material.distinct(gs, ps, k)

def usable(layout: Layout, k: Nat, p: C.Position) -> Bool:
  distinct(layout, k) && Bool.not(V.legacy(W.pieces(p)))

def enabled(+layout: Layout, +k: Nat) -> Bool:
  usable(layout, k, position(layout, k, 64, 0n))
