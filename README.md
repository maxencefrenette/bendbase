# Bendbase

Bendbase aims to build formally verified chess endgame tablebases in Bend that match or beat Syzygy in generation speed, lookup speed and table size.

The [laws](laws/laws.bend) specify what each lookup must return for positions with up to ten pieces and a halfmove clock of zero. The proofs establish that the result is a win, draw or loss for the side to move under optimal play with the fifty-move rule.

## Benchmark

[Full WDL tablebase generation through four men](benchmarks/README.md) on an Apple M3 Pro with eight threads.

| Generator | Wall time | Peak memory (RSS) |
| --- | ---: | ---: |
| Bendbase | 2m 27.48s | 3.36 GiB |
| Syzygy | 18.295s | 94.4 MiB |
