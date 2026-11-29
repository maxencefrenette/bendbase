# Bendbase

Chess win/draw/loss (WDL) tablebases in Bend 2. Results are from the viewpoint of the side to move.

| Material | Generation and probing |
| --- | --- |
| KvK | Every admissible position is a draw. |
| KQvK | Either side can own the queen. The generator builds the move graph once and works backward from the 100-halfmove cutoff. A capture of the queen leads to the KvK draw. |

Use `generate(material)` to build a table and `probe(table, position)` to look up a result. The KQvK table stores positions with halfmove clock zero, no castling rights, and no en passant target. For other admissible KQvK positions, the probe evaluates the remaining plies directly.

## Formal verification

Run `mise run check` to verify the implementation and proofs in [src/](src/) against the [chess and tablebase laws](laws/laws.bend).
