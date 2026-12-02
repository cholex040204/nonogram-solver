# Nonogram Solver

A nonogram solver written for the make.fun bounty
"Build the best nonogram solver, 2 December 2026"
(nonogram-solver-01-run-20261202).

## How it works

- **Exact line solving** by forward/backward dynamic programming:
  for every row and column it computes all placements consistent with the
  known cells and forces every cell all placements agree on, to a fixed
  point over the whole grid.
- **Full probing**: every unknown cell is tried both ways (with propagation
  from just its row and column); a value that contradicts is ruled out, and
  cells both trials agree on are set.
- **Depth-first search**: branches on the unknown cell of the line with the
  fewest consistent placements whose placements disagree most evenly,
  with propagation after every guess.
- **Deterministic**: every budget is counted in work units (line solves),
  never wall time. No clock, no randomness, no environment reads except
  `/input` and `/output`. Two runs write the same bytes.

## Usage

Node 22 runs `node main.ts`. It reads `/input/<id>/puzzle.txt` for every
instance and writes `/output/<id>/solution.txt` (`#` filled, `.` empty).
`MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` override the paths (used by the
kit's `grade-local`).

## Results

Practice-set score 600,000 (6 of 10 instances solved; the four 60-70
puzzles are random planted grids at density ~0.5 that line solving barely
constrains, and they resist the search inside the 60-second budget).
The whole set runs in ~24s locally, well inside the 60s limit.

## License

MIT (`SPDX-License-Identifier: MIT`).
