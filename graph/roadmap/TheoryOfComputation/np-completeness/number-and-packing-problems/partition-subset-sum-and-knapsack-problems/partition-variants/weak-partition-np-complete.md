# WEAK PARTITION is NP-complete

The decision problem WEAK PARTITION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [WEAK PARTITION belongs to NP](weak-partition-mem-np.md), and [PARTITION reduces to WEAK PARTITION](partition-dec-poly-many-one-red-weak-par-2.md), a reduction in the direction from PARTITION to this problem. Since PARTITION is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [WEAK PARTITION as a decision problem](weak-partition-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [WEAK PARTITION belongs to NP](weak-partition-mem-np.md)
- [PARTITION reduces to WEAK PARTITION](partition-dec-poly-many-one-red-weak-par-2.md)
- [PARTITION is NP-complete](../partition-problem/partition-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 3 (1982), 182-195, doi:10.1016/0196-6774(82)90018-9, problem [9] WEAK PARTITION (reference: Shamir, independently rediscovered by van Emde Boas and by Rubin; transformation from PARTITION).
- A. Shamir, "On the cryptocomplexity of knapsack systems", Proc. 11th Annual ACM Symposium on Theory of Computing (1979), 118-129, doi:10.1145/800135.804405.
- P. van Emde Boas, "Another NP-complete partition problem and the complexity of computing short vectors in a lattice", Report 81-04, Department of Mathematics, University of Amsterdam (1981).
