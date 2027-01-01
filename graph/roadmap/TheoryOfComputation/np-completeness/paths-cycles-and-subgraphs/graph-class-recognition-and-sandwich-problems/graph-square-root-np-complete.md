# GRAPH SQUARE ROOT is NP-complete

The decision problem GRAPH SQUARE ROOT belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GRAPH SQUARE ROOT belongs to NP](graph-square-root-mem-np.md), and [SAT reduces to GRAPH SQUARE ROOT](sat-dec-poly-many-one-red-graph-square-r.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- R. Motwani and M. Sudan, "Computing roots of graphs is hard", Discrete Applied Mathematics 54 (1994), 81-88, doi:10.1016/0166-218X(94)00023-9.
- recorded in B. Farzad and M. Karimi, "Square-root finding problem in graphs, a complete dichotomy theorem", arXiv:1210.7684 (2012), Section 1.
