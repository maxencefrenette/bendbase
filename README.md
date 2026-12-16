# Bendbase

Bendbase aims to build formally verified chess endgame tablebases in Bend that match or beat Syzygy in generation speed, lookup speed and table size.

The [laws](laws/laws.bend) specify what each lookup must return for positions with up to ten pieces and a halfmove clock of zero. The proofs establish that the result is a win, draw or loss for the side to move under optimal play with the fifty-move rule.

## Benchmark

[Full WDL tablebase generation through four men](benchmarks/README.md) on an Apple M3 Pro with 11 threads.

| Generator | Median wall time | Peak memory (RSS) |
| --- | ---: | ---: |
| Bendbase (in memory) | 6.14 s | 88.8 MiB |
| Syzygy (Rosetta 2) | 15.03 s | 105.9 MiB |
| Syzygy (local ARM port) | 12.65 s | 134.4 MiB |
