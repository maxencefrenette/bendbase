import Base
import ./previous_mover.bend as PreviousMover
import ./table_address.bend as Addr
import ../laws/move_rules.bend as C
import ./castling.bend as Castle
import ./four_man_material.bend as Officer
import ./four_man_index.bend as Four
import ./four_man_graph.bend as Edges
import ./pawn_index.bend as Pawns
import ./five_man_index.bend as Material
import ./three_man_index.bend as Index
import ./material_weight.bend as W
import ./pawn_value.bend as V

# Every quiet successor of an ordinary position stays in the same layout.
type Pieces is Data:
  FixedPawns{pawns: Pawns.Layout}
  Grouped{groups: Material.Groups, pawns: Material.Pawns}

type Layout is Data:
  Layout{castling: Bool, pieces: Pieces}

def slice_id(layout: Layout) -> Material.Slice:
  match layout:
    case Layout{_, FixedPawns{s}}: Material.Fixed{Pawns.id(s)}
    case Layout{_, Grouped{gs, ps}}: Material.slice_id(Material.tokens(gs, ps))

def pawn_targets(ps: Material.Pawns, tail: List<&2, U32>) -> List<&2, U32>:
  match ps:
    case Nil{}: tail
    case +id <> rest:
      +ep = Pawns.target(Material.white(id), Material.square(id))
      List.filter.put(U32, ep, pawn_targets(rest, tail), U32.is_ne(ep, 64))

def ep_targets(layout: Layout) -> List<&2, U32>:
  match layout:
    case Layout{_, FixedPawns{+s}}:
      +a = Pawns.first_ep(s)
      +b = Pawns.second_ep(s)
      second = List.filter.put(U32, b, [], U32.is_ne(b, 64) && U32.is_ne(a, b))
      List.filter.put(U32, a, second, U32.is_ne(a, 64))
    case Layout{_, Grouped{_, ps}}: pawn_targets(ps, [])

def extras(layout: Layout, b: C.Board, k: Addr.Key) -> C.Board:
  match layout:
    case Layout{_, FixedPawns{s}}: Pawns.extras(s, b, Addr.low(k))
    case Layout{_, Grouped{gs, ps}}: Material.extras(gs, ps, b, k)

def stored_board(layout: Layout, +k: Addr.Key) -> Addr.Key:
  match layout:
    case Layout{False{}, _}: k
    case Layout{True{}, FixedPawns{Pawns.WithPiece{_, _, _, Officer.Rook{}}}}:
      +raw = Addr.low(k)
      Addr.small(Pawns.restore(raw, Pawns.reserved(raw)))
    case Layout{True{}, _}: Addr.without_rights(k)

def stored_rights(layout: Layout, k: Addr.Key) -> U32:
  match layout:
    case Layout{False{}, _}: 0
    case Layout{True{}, FixedPawns{Pawns.WithPiece{_, _, _, Officer.Rook{}}}}: Pawns.reserved(Addr.low(k))
    case Layout{True{}, _}: U32.and(Addr.low(k), 15)

def board_key(+layout: Layout, +k: Addr.Key) -> Addr.Key:
  match layout:
    case Layout{_, FixedPawns{+s}}: Addr.small(Pawns.orient_mobile(Pawns.mirrored(s), s, Addr.low(stored_board(layout, k)), stored_rights(layout, k)))
    case Layout{_, Grouped{_, _}}: stored_board(layout, k)

def rights(+layout: Layout, k: Addr.Key) -> U32:
  match layout:
    case Layout{_, FixedPawns{+s}}: Pawns.orient_rights(Pawns.mirrored(s), stored_rights(layout, k))
    case Layout{_, Grouped{_, _}}: stored_rights(layout, k)

def position(+layout: Layout, +address: Addr.Key, ep: U32, h: Nat) -> C.Position:
  +k = board_key(layout, address)
  C.Pos{extras(layout, Pawns.kings(Addr.low(k)), k), Index.bit(Addr.low(k), 1), rights(layout, address), ep, h}

def packed_key(castle: Bool, s: Pawns.Layout, mobile: U32, rights: U32) -> Addr.Key:
  match castle s:
    case False{} _: Addr.small(mobile)
    case True{} Pawns.WithPiece{_, _, _, Officer.Rook{}}: Addr.small(Pawns.reserve(mobile, rights))
    case True{} _: Addr.with_rights(Addr.small(mobile), rights)

def fixed_key(castle: Bool, +s: Pawns.Layout, mobile: U32, +r: U32) -> Addr.Key:
  +flip = Pawns.mirrored(s)
  packed_key(castle, s, Pawns.orient_mobile(flip, s, mobile, r), Pawns.orient_rights(flip, r))

def grouped_key(castle: Bool, gs: Material.Groups, +p: C.Position) -> Addr.Key:
  match castle:
    case False{}: Material.key(gs, p)
    case True{}: Addr.with_rights(Material.key(gs, p), Castle.rights(p))

def key(layout: Layout, +p: C.Position) -> Addr.Key:
  match layout:
    case Layout{c, FixedPawns{s}}: fixed_key(c, s, Pawns.mobile(p), Castle.rights(p))
    case Layout{c, Grouped{gs, _}}: grouped_key(c, gs, p)

def distinct(layout: Layout, k: Addr.Key) -> Bool:
  match layout:
    case Layout{_, FixedPawns{s}}: Pawns.distinct(s, Addr.low(k))
    case Layout{_, Grouped{gs, ps}}: Material.distinct(gs, ps, k)

def valid_board(+layout: Layout, address: Addr.Key, p: C.Position) -> Bool:
  distinct(layout, board_key(layout, address)) && Castle.consistent(p)

# Reject castling masks from the piece coordinates before constructing a board.
def flags(pieces: Pieces, r: U32, +k: U32) -> Bool:
  match pieces r:
    case _ 0: True{}
    case FixedPawns{Pawns.WithPiece{_, _, +owner, p}} +rights:
      king = C.choose(owner, Four.square(k, 1n), Four.square(k, 7n))
      mask = Four.rook_right(p, owner, king, Four.square(k, 13n))
      U32.is_eq(U32.and(rights, mask), rights)
    case FixedPawns{_} _: False{}
    case Grouped{_, _} _: True{}

def candidate(+s: Layout, +address: Addr.Key) -> Bool:
  match s:
    case Layout{_, +pieces}:
      +k = board_key(s, address)
      distinct(s, k) && flags(pieces, rights(s, address), Addr.low(k))

def available(+s: Layout, +k: Addr.Key, +p: C.Position) -> Bool:
  valid_board(s, k, p) && Bool.not(V.legacy(W.pieces(p)))

def allowed(s: Layout, k: Addr.Key, +p: C.Position) -> Bool:
  available(s, k, p) && PreviousMover.safe(p)

def usable(+layout: Layout, +k: Addr.Key, p: C.Position) -> Bool:
  Edges.gate(candidate(layout, k), u => allowed(layout, k, p))

def enabled(+layout: Layout, +k: Addr.Key) -> Bool:
  Edges.gate(candidate(layout, k), u => allowed(layout, k, position(layout, k, 64, 0n)))
