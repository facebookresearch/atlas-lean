# PATH PUZZLE with complete row and column information is NP-complete

The decision problem PATH PUZZLE with complete row and column information belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PATH PUZZLE with complete row and column information belongs to NP](path-puzzle-mem-np.md), and [SAT reduces to PATH PUZZLE with complete row and column information](sat-dec-poly-many-one-red-path-puzzle.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- J. Bosboom, E. D. Demaine, M. L. Demaine, A. Hesterberg, R. Kimball and J. Kopinsky, "Path puzzles: discrete tomography with a path constraint is hard", Graphs and Combinatorics 36 (2020), 251-267, doi:10.1007/s00373-019-02092-5.
