This codebase is in bend, which lets us prove correctness instead of using tests.

## When using Bend
- Run `bend guide` to learn it
- Use `LAWS.bend` to keep important rules
- Run `bend PROOF.bend` before committing
- Parallelize the code whenever possible

## Invariants and project goals
From most to least important:
- Correctness of the tablebase must be formalized and proven using bend
- `bend PROOF.bend` must run in under 10 seconds
- Generating tables must be at least as fast as syzygy
- Random reads on tables must be at least as fast as syzygy
- The generated tables must be as small as possible

## Scope
- WDL tables for positions with half-move clock 0 (no DTZ, DTM)
