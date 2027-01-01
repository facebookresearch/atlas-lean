# PRECEDENCE CONSTRAINED SCHEDULING is NP-complete

The decision problem PRECEDENCE CONSTRAINED SCHEDULING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PRECEDENCE CONSTRAINED SCHEDULING belongs to NP](precedence-constrained-scheduling-mem-np.md), and [SAT reduces to PRECEDENCE CONSTRAINED SCHEDULING](sat-dec-poly-many-one-red-precedence-con-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS9] PRECEDENCE CONSTRAINED SCHEDULING.
- J. D. Ullman, "NP-complete scheduling problems", Journal of Computer and System Sciences 10 (1975), 384-393, doi:10.1016/S0022-0000(75)80008-0.
