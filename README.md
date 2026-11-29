# Bendbase

Chess win/draw/loss (WDL) tablebases in Bend 2. Results are from the viewpoint of the side to move.

| Material | Generation and probing |
| --- | --- |
| KvK | Every admissible position is a draw. |
| KQvK | King and queen versus king. |
| KBvK | King and bishop versus king. |
| KNvK | King and knight versus king. |

For each three-man class, the generator covers both piece colors and both sides to move. It builds the legal-move graph once and works backward from the 100-halfmove cutoff. Capturing the extra piece leads to the KvK draw.

Use `generate(material)` to build a table and `probe(table, position)` to look up a result. Each three-man table stores positions with halfmove clock zero, no castling rights, and no en passant target. For other admissible positions of the same material, the probe evaluates the remaining plies directly.

## Formal verification

Run `mise run check` to verify the implementation and proofs in [src/](src/) against the [chess and tablebase laws](laws/laws.bend).
