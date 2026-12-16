This codebase is in bend, which lets us prove correctness instead of using tests.

## Human-facing documentation and replies
- Keep `src/` for agents only. Never link to files there or ask readers to inspect them.

## When using Bend
- Run `bend guide` to learn it
- The chess and tablebase laws live in `laws/`. Get explicit human approval before editing any file there.
- Run `mise run check` before committing to verify the implementation against the laws.
  - The bend `--verdict` check is not necessary.
- Parallelize the code whenever possible

## Invariants and project goals
From most to least important:
- Correctness of the tablebase must be formalized and proven using bend
- `mise run check` must run in under 10 seconds
- Generating tables must be at least as fast as syzygy
- Random reads on tables must be at least as fast as syzygy
- The generated tables must be as small as possible

## Scope
- WDL tables for positions with half-move clock 0 (no DTZ, DTM)
