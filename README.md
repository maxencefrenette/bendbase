# Bendbase

Chess WDL tablebases in Bend 2 with a formalized proof of correctness. WIP.

Supported material configurations:
* KvK


## Formal verification

The aws are in [laws/laws.bend](laws/laws.bend). The tablebase implementation and proofs are in [src/](src/).
Run `mise run check` to check that the implementation matches the laws.
