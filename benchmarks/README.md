# Bendbase

Bendbase is a chess endgame tablebase written in Bend 2. The tablebase is provably correct using Bend's proof system. The next goals of the project are to make is as fast, memory-efficient and storage-efficient as Syzygy. For now, this is a WDL-only tablebase.

# Full WDL tablebase through four men

Both generators ran on an Apple M3 Pro with eight threads.

| Generator | Wall time | Peak memory (RSS) |
| --- | ---: | ---: |
| Bendbase | 2m 27.48s | 3.36 GiB |
| Syzygy | 18.295s | 94.4 MiB |

Bendbase includes castling and counts results in memory. Syzygy ran under Rosetta 2 and wrote compressed files to disk. Peak memory is the largest resident size of any one generator process.
