# GRAPH COLORING ON PLANAR GRAPHS OF MAXIMUM DEGREE 4 is NP-complete

The decision problem GRAPH COLORING ON PLANAR GRAPHS OF MAXIMUM DEGREE 4 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CHROMATIC NUMBER for planar graphs of maximum degree 4 belongs to NP](chromatic-number-planar-max-degree-four-2-2.md), and [SAT reduces to CHROMATIC NUMBER for planar graphs of maximum degree 4](sat-dec-poly-many-one-red-chromatic-numb-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (CHROMATIC NUMBER), p. 191, comment ("remains NP-complete ... for K = 3, for planar graphs having no vertex degree exceeding 4").
- M. R. Garey, D. S. Johnson and L. Stockmeyer, "Some simplified NP-complete graph problems", Theoretical Computer Science 1(3) (1976), 237-267, doi:10.1016/0304-3975(76)90059-1.
