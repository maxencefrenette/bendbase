# Bendbase

Formally verified chess win/draw/loss (WDL) tablebases in Bend 2. WIP. It works, but it's slow and tables are large.

## Three-man generation

Run `mise run bench-three-man` to build the complete three-man WDL set in memory and count its entries. The benchmark uses eight CPU threads by default. Set `BEND_THREADS` to change that.

In Bend, import `src/three_man_set.bend` and call `generate()` once. Call `table(book, kind)` to select a table for `Laws.probe`. The set shares the four officer tables with pawn promotions and includes both colors, rook castling rights, and the en-passant planes after a pawn double push.

## Four-man generation

Run `mise run bench-four-man` to generate the complete four-man WDL set in memory. The 55 ways to distribute two extra pieces between White and Black reduce to 30 material classes under color reflection. The timer includes the three-man dependencies, the 30 classes, and a final WDL census. It prints elapsed time at the start of each class. The default is eight threads, configurable with `BEND_THREADS`.

Import `src/four_man_set.bend` and call `generate()` once. Use `table(book, kind)` to select the public table for either army and castling kind. Pawn promotions reuse the officer tables. To probe a reflected layout, the generator swaps the armies and the side to move, reflects ranks and the en-passant target, and exchanges white and black castling rights. This preserves WDL for the side to move.

For pawnless material, the generator solves reflected and rotated positions together when castling rights are empty. It builds reverse moves in tiles. Each pair of color-reflected layouts shares a retrograde solve and a stored WDL table. The generator checks the distances against the legal moves in each orientation. Castling uses addresses where the kings would otherwise coincide. Finished tables pack groups of 16 WDL values into a word.

The census covers 20 officer pairs, 5,280 ordinary pawn planes, and 1,632 en-passant planes. Of these entries, 16 officer orientations, 2,616 ordinary pawn planes, and 808 en-passant planes reuse their color reflection. WDL totals count logical slots in both orientations, including padding for invalid positions.

For the graph benchmark, the white rook is on f6 and the white queen is on rank 1 or 2. Varying both kings and the side to move gives 121,024 distinct KQRvK placements and turns. On an Apple M3 Pro with four threads, building this move graph took 79.638 seconds with the original board representation and 2.744 seconds with the sparse board. Timing starts after generating the capture tables.

### Full-set benchmark

On an Apple M3 Pro with 18 GiB of memory and eight worker threads, Bend generated and counted **1,727,004,672 logical WDL slots in 3h45m07s**. The process used 3.79 GiB peak RSS and had a 4.05 GiB peak memory footprint. The total includes 6m03s paused for low battery and 7s of system sleep, giving approximately **3h38m57s of active generation and counting**. Wall time was measured from process start through final output. The external timer reported the time of the first battery pause.

| Stage | Wall time |
| --- | ---: |
| Three-man dependencies | 1m35s |
| 20 pawnless classes | 1h46m57s |
| 10 classes with pawns | 1h56m31s |
| Final census and exit | 4s |

On the same machine, Syzygy generated the five three-man and 30 four-man WDL files in **18.295s** with eight threads under Rosetta 2. That run included compression and disk output. All 35 files matched the published checksums. Bend generates in memory, includes castling, and checks its solutions against the legal moves. [Syzygy generator and checksums](https://github.com/syzygy1/tb/tree/0bb8aeee525f364bb750f96df312a1a7c9b54398)

<details>
<summary>Wall time by material</summary>

| Both extras on one side | Time | One extra on each side | Time |
| --- | ---: | --- | ---: |
| KQQvK | 4m30s | KQvKQ | 4m21s |
| KQRvK | 7m42s | KQvKR | 7m30s |
| KQBvK | 7m20s | KQvKB | 7m09s |
| KQNvK | 6m55s | KQvKN | 6m57s |
| KQPvK | 11m21s | KQvKP | 11m22s |
| KRRvK | 3m33s | KRvKR | 3m37s |
| KRBvK | 6m33s | KRvKB | 6m13s |
| KRNvK | 6m23s | KRvKN | 6m04s |
| KRPvK | 23m56s | KRvKP | 29m59s |
| KBBvK | 3m13s | KBvKB | 2m56s |
| KBNvK | 5m57s | KBvKN | 5m07s |
| KBPvK | 9m08s | KBvKP | 7m56s |
| KNNvK | 2m20s | KNvKN | 2m37s |
| KNPvK | 8m03s | KNvKP | 7m43s |
| KPPvK | 3m30s | KPvKP | 3m33s |

The battery pauses and system sleep occurred during KRvKP.

</details>
