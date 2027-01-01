# MINESWEEPER CONSISTENCY is NP-complete

The Minesweeper consistency decision problem lies
in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINESWEEPER CONSISTENCY belongs to NP](minesweeper-mem-np.md), and [SAT reduces to MINESWEEPER CONSISTENCY](sat-dec-poly-many-one-red-minesweeper.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Richard Kaye, "Minesweeper is NP-complete" (2000).
