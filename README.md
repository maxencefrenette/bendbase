# Bendbase

Chess win/draw/loss (WDL) tablebases in Bend 2. Results are from the viewpoint of the side to move.

The tablebase supports every material class with at most ten men, counting both kings. There are 12,190 ten-man material classes up to exchanging colors, including 8,955 with pawns.

`TableKind{has_castling_rights, white, black}` selects a table. Each army counts pawns, knights, bishops, rooks and queens in that order, with one implicit king. The generator shares material tables across color swaps. The castling flag selects a separate table for positions where either side retains a right.

```bend
import Base
import ./laws/move_rules.bend as Chess
import ./laws/laws.bend as Laws
import ./laws/material.bend as Material
import ./src/proof.bend as Proof

def krvk(castling: Bool) -> Laws.TableKind:
  Laws.TableKind{castling, Material.Army{0n, 0n, 0n, 1n, 0n}, Material.Army{0n, 0n, 0n, 0n, 0n}}

def table_for(position: Chess.Position) -> Laws.Table:
  Laws.generate(Laws.table_kind(position))
```

`Laws.supported(kind)` checks the ten-man limit. Both castling settings support en passant and return the WDL for the side to move at the supplied halfmove clock. Probing a table with the wrong castling flag returns `None{}`. Stored entries use clock zero. Castling tables index the four rights individually. Moving a king or rook, castling, or capturing a home rook leads to the entry for the resulting rights. Pawn tables store the en passant targets a double push can create. The probe uses the proven evaluator when it has no matching entry.

The generator builds a legal-move graph and works backward from the draw at halfmove 100. Quiet moves read the next clock layer. Captures and pawn moves read a clock-zero table. Captures can reach a three-man table, including KRvK or KPvK. Promotion can reach any of the four officer types.

For each class with five or more men, the generator builds the smaller capture tables first, then the same-size promotion tables in order of increasing pawn count. It solves distinct color assignments in parallel. Identical officers of one color share a single index for each set of occupied squares. Ten-man position indices use up to 61 bits for ordinary tables and 65 bits for castling tables.

Pawnful tables group positions by fixed pawn squares. The generator solves slices in order of increasing distance to promotion, and visits one pawn placement at a time, so both single and double pushes can reuse earlier results. A double push preserves its en passant target for the reply. The WDL tries store a single entry for any subtree whose positions have the same result.

## Formal verification

Run `mise run check` to check the implementation against the [chess and tablebase laws](laws/laws.bend). Run `bend check.bend --verdict` to verify the proofs with the independent BendTT kernel.
