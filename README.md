# Bendbase

Formally verified chess win/draw/loss (WDL) tablebases in Bend 2. WIP. It works, but it's slow and tables are large.

## Three-man generation

Run `mise run bench-three-man` to build the complete three-man WDL set in memory and count its entries. The benchmark uses eight CPU threads by default. Set `BEND_THREADS` to change that.

In Bend, import `src/three_man_set.bend` and call `generate()` once. Call `table(book, kind)` to select a table for `Laws.probe`. The set shares the four officer tables with pawn promotions and includes both colors, rook castling rights, and the en-passant planes after a pawn double push.
