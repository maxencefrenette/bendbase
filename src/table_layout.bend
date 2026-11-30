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

def slice_id(layout: Layout) -> Material.Slice:
  match layout:
    case FixedPawns{s}: Material.Fixed{Pawns.id(s)}
    case Grouped{gs, ps}: Material.slice_id(Material.tokens(gs, ps))

def pawn_targets(ps: Material.Pawns, tail: List<&2, U32>) -> List<&2, U32>:
  match ps:
    case Nil{}: tail
    case +id <> rest:
      +ep = Pawns.target(Material.white(id), Material.square(id))
      List.filter.put(U32, ep, pawn_targets(rest, tail), U32.is_ne(ep, 64))

def ep_targets(layout: Layout) -> List<&2, U32>:
  match layout:
    case FixedPawns{+s}:
      +a = Pawns.first_ep(s)
      +b = Pawns.second_ep(s)
      second = List.filter.put(U32, b, [], U32.is_ne(b, 64) && U32.is_ne(a, b))
      List.filter.put(U32, a, second, U32.is_ne(a, 64))
    case Grouped{_, ps}: pawn_targets(ps, [])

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
