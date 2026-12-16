# Full WDL tablebase through four men

Each generator ran five times on an Apple M3 Pro with 11 threads. The runs alternated between generators and started with no tables. Peak memory is the highest RSS of any single generator process across the five runs.

| Generator | Median wall time | Peak memory (RSS) |
| --- | ---: | ---: |
| Bendbase (in memory) | 6.14 s | 88.8 MiB |
| Syzygy (Rosetta 2) | 15.03 s | 105.9 MiB |
| Syzygy (local ARM port) | 12.65 s | 134.4 MiB |

Bendbase generated and counted the results in memory, including castling and en passant. Timings exclude compilation and Clang profile training. Training used one untimed generation. The benchmark reuses only the compiled executable.

[Syzygy](https://github.com/syzygy1/tb/tree/0bb8aeee525f364bb750f96df312a1a7c9b54398) also compressed and wrote 35 WDL files. Both builds used a macOS file mapping fix. The local ARM port replaced x86 instructions with native equivalents. Both builds reproduced the same 35 files byte for byte and passed the upstream checksums.
