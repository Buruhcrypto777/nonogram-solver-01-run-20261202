# Nonogram Solver — exact line solving + deterministic search

A tiny nonogram solver in a single `main.ts` (Node 22, no dependencies). Each
line is solved exactly with a forward/backward dynamic program over its block
placements: any cell that is filled in every consistent placement, or empty in
every one, is fixed, and lines are re-solved to a fixed point. Puzzles that
line solving alone cannot finish are resolved by deterministic backtracking
over the most constrained line, filled first, with a fixed node budget so two
runs always produce the same bytes.

[![Nonogram Solver](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Buruhcrypto777/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Buruhcrypto777/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

Play on [make.fun](https://make.fun/r/1dmvtzwc)
