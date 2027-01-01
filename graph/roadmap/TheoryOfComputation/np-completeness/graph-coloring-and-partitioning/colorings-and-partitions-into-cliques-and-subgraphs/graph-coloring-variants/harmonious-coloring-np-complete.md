# HARMONIOUS COLORING is NP-complete

The decision problem HARMONIOUS COLORING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HARMONIOUS COLORING belongs to NP](harmonious-coloring-mem-np.md), and [SAT reduces to HARMONIOUS COLORING](sat-dec-poly-many-one-red-harmonious-col-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- J. E. Hopcroft and M. S. Krishnamoorthy, "On the harmonious coloring of graphs", SIAM Journal on Algebraic and Discrete Methods 4 (1983), 306-311, doi:10.1137/0604032.
