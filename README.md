# nonogram-solver-01 — entry

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/labibhanafi/nonogram-solver-01-run-20261202-entry/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/labibhanafi/nonogram-solver-01-run-20261202-entry/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

An exact solver for the dense, near-unique random nonograms of
[nonogram-solver-01-run-20261202](https://make.fun/bounty/nonogram-solver-01-run-20261202):
every line's placements form a regular language over a small automaton
(gap states and run states), a forward/backward pass over it yields the
cells the line forces plus its exact placement count, and propagation
applies forced cells to a fixpoint. Search then branches inside the line
with the fewest unknowns left — over its placements when there are few,
otherwise over the cell whose two values split its placements most
evenly, likelier value first. Puzzles are taken smallest first under a
shared budget counted in branch work, never the clock, so two runs are
byte-identical; a puzzle the budget cannot finish still gets a
format-valid grid.
