# RECTILINEAR TRAVELING SALESMAN is NP-complete

The decision problem [RECTILINEAR TRAVELING SALESMAN](rectilinear-traveling-salesman-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RECTILINEAR TRAVELING SALESMAN belongs to NP](rectilinear-traveling-salesman-mem-np.md), and [SAT reduces to RECTILINEAR TRAVELING SALESMAN](sat-dec-poly-many-one-red-rectilinear-tr.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND23] GEOMETRIC TRAVELING SALESMAN, p. 212, comment: "Remains NP-complete in the strong sense if the distance measure is replaced by the L₁ "rectilinear" metric".
- M. R. Garey, R. L. Graham, and D. S. Johnson, "Some NP-complete geometric problems", Proc. 8th Annual ACM Symposium on Theory of Computing (1976), 10-22, doi:10.1145/800113.803626.
