# PRECEDENCE CONSTRAINED SCHEDULING ON HIERARCHIC PARALLEL ORDERS is NP-complete

The decision problem PRECEDENCE CONSTRAINED SCHEDULING ON HIERARCHIC PARALLEL ORDERS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PRECEDENCE CONSTRAINED SCHEDULING for hierarchic parallel graphs belongs to NP](precedence-constrained-scheduling-hierar-2-2.md), and [SAT reduces to PRECEDENCE CONSTRAINED SCHEDULING for hierarchic parallel graphs](sat-dec-poly-many-one-red-precedence-con-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- E. W. Mayr, "Well structured parallel programs are not easier to schedule", Report STAN-CS-81-880, Department of Computer Science, Stanford University (1981), Theorem 1.
- D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 4 (1983), 189-203, doi:10.1016/0196-6774(83)90045-7, PRECEDENCE CONSTRAINED SCHEDULING [SS9].
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS9] PRECEDENCE CONSTRAINED SCHEDULING.
