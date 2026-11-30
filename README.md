# Bendbase

Chess win/draw/loss (WDL) tablebases in Bend 2. Results are from the viewpoint of the side to move.

| Material | Supported classes |
| --- | --- |
| Two or three men | KvK, KQvK, KBvK, KNvK |
| Two officers on the same side | KQQvK, KQRvK, KQBvK, KQNvK, KRRvK, KRBvK, KRNvK, KBBvK, KBNvK, KNNvK |
| One officer per side | KQvKQ, KQvKR, KQvKB, KQvKN, KRvKR, KRvKB, KRvKN, KBvKB, KBvKN, KNvKN |
| Pawn and companion on the same side | KQPvK, KRPvK, KBPvK, KNPvK, KPPvK |
| Pawn and companion on opposite sides | KQvKP, KRvKP, KBvKP, KNvKP, KPvKP |

Use `generate(material)` to build a table and `probe(table, position)` to look up a result. Each class covers both color assignments and either side to move. Tables store positions with halfmove clock zero, no castling rights, and no en passant target. Probes of other admissible positions with matching material evaluate the remaining plies directly.

Use the material name from the laws to select a table. This example builds KPvKP.

```bend
import ./laws/material.bend as Material
import ./laws/laws.bend as Laws
import ./src/proof.bend as Proof

def pawn_against_pawn() -> Laws.Table:
  Laws.generate(Material.KPvKP{})
```

The generator builds a legal-move graph and works backward from the draw at halfmove 100. Quiet moves read the next clock layer. Captures and pawn moves read a clock-zero table. Captures can reach private KRvK and KPvK tables. Promotion can reach any of the four officer types.

Pawnful tables group positions by fixed pawn squares. The generator solves slices in order of increasing distance to promotion, so both single and double pushes can reuse earlier results. A double push preserves its en passant target for the reply. The published table keeps the ordinary clock-zero plane. Four-man WDL tries share a single entry for any subtree whose positions have the same result.

## Formal verification

Run `mise run check` to check the implementation against the [chess and tablebase laws](laws/laws.bend). Run `bend check.bend --verdict` to verify the proofs with the independent BendTT kernel.
