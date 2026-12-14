# Bendbase

Bendbase generates formally verified chess endgame tablebases in Bend 2. A probe returns a win, draw, or loss for the side to move under optimal play.

## What the proofs guarantee

For every covered position `p` with a halfmove clock of zero and consistent castling and en passant information, probing its table must give the same result as optimal play under the fifty-move rule.

```bend
probe(generate(table_kind(p)), p) == Some{value(p)}
```

The laws cover admissible positions with up to ten pieces, counting both kings. A position with castling rights uses a different table from one without them. The probe guarantee uses two local checks instead of requiring a full game history.

- Each castling right requires the king and corresponding rook of that color on their starting squares. The path may be blocked.
- An en passant target must be consistent with the opponent's last double pawn push. The starting square and target must be empty, with the pawn on its destination square. No capture needs to be available.

- [Tablebase laws](laws/laws.bend) define the probe guarantee, optimal play, and the fifty-move rule.
- [Material](laws/material.bend) defines which positions are covered.
- [Move rules](laws/move_rules.bend) define legal moves and their effects.

## Check the proofs

```sh
mise run check
```

The proof check runs independently of table generation. See [benchmarks](benchmarks/README.md) for the three-man and four-man commands and results.
