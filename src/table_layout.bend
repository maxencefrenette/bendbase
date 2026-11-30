import Base
import ./table_address.bend as Addr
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

def extras(layout: Layout, b: C.Board, k: Addr.Key) -> C.Board:
  match layout:
    case FixedPawns{s}: Pawns.extras(s, b, Addr.low(k))
    case Grouped{gs, ps}: Material.extras(gs, ps, b, k)

def position(layout: Layout, +k: Addr.Key, ep: U32, h: Nat) -> C.Position:
  C.Pos{extras(layout, Pawns.kings(Addr.low(k)), k), Index.bit(Addr.low(k), 1), 0, ep, h}

def key(layout: Layout, p: C.Position) -> Addr.Key:
  match layout:
    case FixedPawns{_}: Addr.small(Pawns.mobile(p))
    case Grouped{gs, _}: Material.key(gs, p)

def distinct(layout: Layout, k: Addr.Key) -> Bool:
  match layout:
    case FixedPawns{s}: Pawns.distinct(s, Addr.low(k))
    case Grouped{gs, ps}: Material.distinct(gs, ps, k)

def usable(layout: Layout, k: Addr.Key, p: C.Position) -> Bool:
  distinct(layout, k) && Bool.not(V.legacy(W.pieces(p)))

def enabled(+layout: Layout, +k: Addr.Key) -> Bool:
  usable(layout, k, position(layout, k, 64, 0n))
