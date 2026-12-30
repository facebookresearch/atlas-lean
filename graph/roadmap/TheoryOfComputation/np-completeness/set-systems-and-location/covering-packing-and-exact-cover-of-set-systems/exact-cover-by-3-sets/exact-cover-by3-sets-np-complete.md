# EXACT COVER BY 3-SETS is NP-complete

The decision problem EXACT COVER BY 3-SETS is in
NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EXACT COVER BY 3-SETS belongs to NP](exact-cover-by3-sets-mem-np.md), and [SAT reduces to EXACT COVER BY 3-SETS](sat-dec-poly-many-one-red-exact-cover-by.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), EXACT COVER BY 3-SETS.
