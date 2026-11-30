# Bendbase

Chess win/draw/loss (WDL) tablebases in Bend 2. Results are from the viewpoint of the side to move.

The tablebase covers every admissible position with at most ten men, counting both kings. There are 12,190 ten-man material classes up to exchanging colors, including 8,955 with pawns.

`Material.supported(material)` checks coverage from the piece counts for the two sides in either order. To generate the table for a board, pass its armies directly.

```bend
import ./laws/move_rules.bend as Chess
import ./laws/material.bend as Material
import ./laws/laws.bend as Laws
import ./src/proof.bend as Proof

def table_for(board: Chess.Board) -> Laws.Table:
  Laws.generate(Material.armies(board))
```

`probe(table, position)` returns the WDL result for either side to move with the position’s castling rights, en passant target, and halfmove clock. Stored positions use clock zero and no castling rights. Pawn tables with five or more men also store the en passant targets that a double push can create. Other admissible positions of the same material use the proven evaluator as needed.

The generator builds a legal-move graph and works backward from the draw at halfmove 100. Quiet moves read the next clock layer. Captures and pawn moves read a clock-zero table. Captures can reach a three-man table, including KRvK or KPvK. Promotion can reach any of the four officer types.

For each class with five or more men, the generator builds the smaller capture tables first, then the same-size promotion tables in order of increasing pawn count. It solves distinct color assignments in parallel. Identical officers of one color share a single index for each set of occupied squares. Ten-man position indices can use up to 61 bits.

Pawnful tables group positions by fixed pawn squares. The generator solves slices in order of increasing distance to promotion, and visits one pawn placement at a time, so both single and double pushes can reuse earlier results. A double push preserves its en passant target for the reply. The WDL tries store a single entry for any subtree whose positions have the same result.

## Formal verification

Run `mise run check` to check the implementation against the [chess and tablebase laws](laws/laws.bend). Run `bend check.bend --verdict` to verify the proofs with the independent BendTT kernel.
