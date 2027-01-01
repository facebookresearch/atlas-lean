# HARMONIOUS COLORING OF TREES is NP-complete

The decision problem HARMONIOUS COLORING OF TREES belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HARMONIOUS COLORING OF TREES belongs to NP](harmonious-coloring-trees-mem-np.md), and [SAT reduces to HARMONIOUS COLORING OF TREES](sat-dec-poly-many-one-red-harmonious-col.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- K. Edwards and C. McDiarmid, "The complexity of harmonious colouring for trees", Discrete Applied Mathematics 57 (1995), 133-144, doi:10.1016/0166-218X(94)00100-R.
