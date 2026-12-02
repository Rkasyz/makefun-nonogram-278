[![competition](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Rkasyz/makefun-nonogram-278/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Rkasyz/makefun-nonogram-278/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram solver — make.fun nonogram-solver-01-run-20261202

`main.ts` (Node 22, standard library only) answers a set of 10 nonograms in
one run: it reads `/input/<id>/puzzle.txt` for each instance and writes
`/output/<id>/solution.txt` (`#` filled, `.` empty, one line per row).

## Approach

All code is written from scratch for this entry (no copied solver code).

1. **Exact line solving.** Each row/column is solved by forward/backward
   dynamic programming over its block placements: a cell is set only when
   every placement consistent with the known cells agrees on it. Lines are
   re-solved to a fixed point through a dirty-line worklist.
2. **Probing.** Every unknown cell is tried filled and empty (each trial a
   propagation from that cell's row and column only). A value that
   contradicts is ruled out; cells both trials agree on are set. Probing is
   the engine that cracks the 40–50 puzzles, and it stops after one pass
   when it moves nothing, so it is cheap on puzzles it cannot help.
3. **Depth-first search.** When propagation and probing stall, the solver
   branches on the line with the fewest placements (placements counted by a
   capped DP): whole-line placements when a line has at most 4, otherwise
   the unknown cell of that line whose fill count is closest to half the
   placements. FILLED is tried first.

## Budgets and determinism

There is no clock anywhere in the program: every budget is counted in work
units (roughly one DP cell of a line solve), so two executions of one run
write the same bytes. One work budget is shared across the set's 10
instances, split by size tier (small ≤900 cells, medium ≤2500, big above),
with a reserve so an instance may use leftover budget without starving the
later instances. Probing may use up to 70% of an instance's budget. An
instance whose search runs out of budget still gets a format-valid
best-effort grid (unknown cells written empty), so every instance is always
answered.

## Local results

- Practice set: 6/10 solved (i001–i006), ~7.5 s locally. The house
  baseline (line-guess 1.0.0) scores 4/10 on the same set.
- Three further sets drawn with the kit's own generator: 6/10 each time,
  baseline 3–4/10. Score 600,000 vs baseline 300,000–400,000.
- The 60–70 puzzles are near-unconstrained after line solving (a branch
  decision determines ~1.5 cells on average), so they are left as bounded
  best-effort attempts; the kit's own reference search fails them too.

## Files

- `main.ts` — the solver (the entrypoint).
- `LICENSE` — MIT, the kit starter's licence.
