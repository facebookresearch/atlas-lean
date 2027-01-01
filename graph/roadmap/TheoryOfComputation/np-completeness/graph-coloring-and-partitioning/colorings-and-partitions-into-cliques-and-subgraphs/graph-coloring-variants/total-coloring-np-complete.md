# TOTAL COLORING is NP-complete

The decision problem TOTAL COLORING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TOTAL COLORING belongs to NP](total-coloring-mem-np.md), and [SAT reduces to TOTAL COLORING](sat-dec-poly-many-one-red-total-coloring-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- A. Sánchez-Arroyo, "Determining the total colouring number is NP-hard", Discrete Mathematics 78 (1989), 315-319, doi:10.1016/0012-365X(89)90187-8.
- C. J. H. McDiarmid and A. Sánchez-Arroyo, "Total colouring regular bipartite graphs is NP-hard", Discrete Mathematics 124 (1994), 155-162, doi:10.1016/0012-365X(92)00058-Y.
