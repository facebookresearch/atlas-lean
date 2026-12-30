# CONSECUTIVE SETS is NP-complete

The CONSECUTIVE SETS decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONSECUTIVE SETS belongs to NP](consecutive-sets-mem-np.md), and [SAT reduces to CONSECUTIVE SETS](sat-dec-poly-many-one-red-consecutive-se.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR18] CONSECUTIVE SETS.
- L. T. Kou, "Polynomial complete consecutive information retrieval problems", SIAM Journal on Computing 6 (1977), 67-75, doi:10.1137/0206004.
