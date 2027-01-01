# PREEMPTIVE WEIGHTED COMPLETION TIME ON m PARALLEL MACHINES is NP-complete

For every natural number $m_0 \ge 2$, the decision problem PREEMPTIVE WEIGHTED COMPLETION TIME ON $m$ PARALLEL MACHINES belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PREEMPTIVE SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP for every fixed number `m ≥ 2` of processors (`Pm|pmtn|Σw_iC_i`)](part-01/preemptive-parallel-fixed-machines-weigh-2-2.md), and [SAT reduces to PREEMPTIVE SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME for every fixed number `m ≥ 2` of processors (`Pm|pmtn|Σw_iC_i`)](part-01/sat-dec-poly-many-one-red-preemptive-par.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- R. McNaughton, "Scheduling with deadlines and loss functions", Management Science 6 (1959), 1-12, doi:10.1287/mnsc.6.1.1.
- J. K. Lenstra, A. H. G. Rinnooy Kan and P. Brucker, "Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X (Theorem 3(b) for `m = 2`, Theorem 1(c) for `m ≥ 2`).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS13], comment.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück (`Pm|pmtn|Σw_iC_i`, maximal pseudo-polynomially solvable, citing McNaughton 1959).
