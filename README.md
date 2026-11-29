# Bendbase

Chess WDL tablebases in Bend 2 with a formalized proof of correctness. WIP.

Supported material configurations:
* KvK

The WDL laws are in [laws/laws.bend](laws/laws.bend), alongside the reference chess rules and material definitions they use. The tablebase implementation and proofs are in [src/](src/).

Run the proof from the repository root with `mise run check`.
