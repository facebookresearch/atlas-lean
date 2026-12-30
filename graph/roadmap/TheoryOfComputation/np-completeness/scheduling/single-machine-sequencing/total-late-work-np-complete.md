# SINGLE-MACHINE TOTAL LATE WORK is NP-complete

The decision problem SINGLE-MACHINE TOTAL LATE WORK belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SINGLE-MACHINE TOTAL LATE WORK belongs to NP](part-03/total-late-work-mem-np.md), and [SAT reduces to SINGLE-MACHINE TOTAL LATE WORK](part-03/sat-dec-poly-many-one-red-total-late-wor.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- C. N. Potts and L. N. Van Wassenhove, "Single machine scheduling to minimize total late work", Operations Research 40 (1992), 586-595, doi:10.1287/opre.40.3.586.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS1] (the definition of a one-processor schedule).
