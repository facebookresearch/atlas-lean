# SUDOKU is NP-complete

The decision problem SUDOKU lies in NP, and every decision problem
in NP has a polynomial-time many-one reduction to SUDOKU.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SUDOKU belongs to NP](sudoku-mem-np.md), and [SAT reduces to SUDOKU](sat-dec-poly-many-one-red-sudoku.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Takayuki Yato and Takahiro Seta, "Complexity and completeness of finding another solution and its application to puzzles" (2003).
