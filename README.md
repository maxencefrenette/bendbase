# Bendbase

Chess win/draw/loss (WDL) tablebases in Bend 2. Results are from the viewpoint of the side to move.

The tablebase covers every admissible position with two, three, or four men, counting both kings. The remaining men can be queens, rooks, bishops, knights, or pawns of either color.

`generate(material)` takes the piece counts for the two sides in either order. To build the table for a board, pass its armies directly.

```bend
import ./laws/move_rules.bend as Chess
import ./laws/material.bend as Material
import ./laws/laws.bend as Laws
import ./src/proof.bend as Proof

def table_for(board: Chess.Board) -> Laws.Table:
  Laws.generate(Material.armies(board))
```

`probe(table, position)` returns the WDL result for either side to move with the position’s castling rights, en passant target, and halfmove clock. Stored positions use clock zero, no castling rights, and no en passant target. Other admissible positions of the same material use the proven evaluator as needed.

The generator builds a legal-move graph and works backward from the draw at halfmove 100. Quiet moves read the next clock layer. Captures and pawn moves read a clock-zero table. Captures can reach a three-man table, including KRvK or KPvK. Promotion can reach any of the four officer types.

Pawnful tables group positions by fixed pawn squares. The generator solves slices in order of increasing distance to promotion, so both single and double pushes can reuse earlier results. A double push preserves its en passant target for the reply. The published table keeps the ordinary clock-zero plane. Four-man WDL tries share a single entry for any subtree whose positions have the same result.

## Formal verification

Run `mise run check` to check the implementation against the [chess and tablebase laws](laws/laws.bend). Run `bend check.bend --verdict` to verify the proofs with the independent BendTT kernel.
