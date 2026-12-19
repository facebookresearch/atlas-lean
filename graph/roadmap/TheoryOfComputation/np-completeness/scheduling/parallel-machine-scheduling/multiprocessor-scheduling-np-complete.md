# MULTIPROCESSOR SCHEDULING is NP-complete

The decision problem MULTIPROCESSOR SCHEDULING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTIPROCESSOR SCHEDULING belongs to NP](part-01/multiprocessor-scheduling-mem-np.md), and [PARTITION reduces to MULTIPROCESSOR SCHEDULING](part-01/partition-dec-poly-many-one-red-multipro.md), a reduction in the direction from PARTITION to this problem. Since PARTITION is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MULTIPROCESSOR SCHEDULING as a decision problem](multiprocessor-scheduling-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTIPROCESSOR SCHEDULING belongs to NP](part-01/multiprocessor-scheduling-mem-np.md)
- [PARTITION reduces to MULTIPROCESSOR SCHEDULING](part-01/partition-dec-poly-many-one-red-multipro.md)
- [PARTITION is NP-complete](../../number-and-packing-problems/partition-subset-sum-and-knapsack-problems/partition-problem/partition-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS8] MULTIPROCESSOR SCHEDULING (transformation from PARTITION, Section 3.2.1).
- M. R. Garey and D. S. Johnson, ""Strong" NP-completeness results: motivation, examples, and implications", Journal of the ACM 25 (1978), 499-508, doi:10.1145/322077.322090.
- J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker, "Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X, Theorem 3(a).
