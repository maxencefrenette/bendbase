# Bendbase

Chess win/draw/loss (WDL) tablebases in Bend 2. Results are from the viewpoint of the side to move.

| Material | Supported classes |
| --- | --- |
| Two or three men | KvK, KQvK, KBvK, KNvK |
| Two extra pieces on the same side | KQQvK, KQRvK, KQBvK, KQNvK, KRRvK, KRBvK, KRNvK, KBBvK, KBNvK, KNNvK |
| One extra piece per side | KQvKQ, KQvKR, KQvKB, KQvKN, KRvKR, KRvKB, KRvKN, KBvKB, KBvKN, KNvKN |

Use `generate(material)` to build a table and `probe(table, position)` to look up a result. Each class covers both color assignments and either side to move. Tables store positions with halfmove clock zero, no castling rights, and no en passant target. Probes of other admissible positions with matching material evaluate the remaining plies directly.

The generator builds the legal-move graph once per material and color assignment. It works backward from the draw at halfmove 100. Quiet moves read the preceding WDL layer. A four-man capture resets the clock and reads the table for the surviving material, including KRvK. A capture of the last extra piece leads to KvK. Four-man tables share a single WDL entry for any subtree whose positions all have the same result.

## Formal verification

Run `mise run check` to check the implementation against the [chess and tablebase laws](laws/laws.bend). Run `bend check.bend --verdict` to verify the proofs with the independent BendTT kernel.
