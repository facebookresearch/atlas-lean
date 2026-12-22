# WEAK PARTITION WITH BOUNDED COEFFICIENTS is NP-complete

For every natural number $K \ge 1$, the decision problem WEAK PARTITION WITH BOUNDED COEFFICIENTS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [WEAK PARTITION with coefficients bounded by `K` belongs to NP for every fixed positive integer `K`](weak-partition-bounded-coefficients-mem.md), and [PARTITION reduces to WEAK PARTITION with coefficients bounded by `K` for every fixed positive integer `K`](partition-dec-poly-many-one-red-weak-par.md), a reduction in the direction from PARTITION to this problem. Since PARTITION is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [WEAK PARTITION WITH BOUNDED COEFFICIENTS as a decision problem](weak-partition-bounded-coefficients-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [WEAK PARTITION with coefficients bounded by `K` belongs to NP for every fixed positive integer `K`](weak-partition-bounded-coefficients-mem.md)
- [PARTITION reduces to WEAK PARTITION with coefficients bounded by `K` for every fixed positive integer `K`](partition-dec-poly-many-one-red-weak-par.md)
- [PARTITION is NP-complete](../partition-problem/partition-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 3 (1982), 182-195, doi:10.1016/0196-6774(82)90018-9, problem [9] WEAK PARTITION, comment ("This problem remains NP-complete even if we allow solutions with |xᵢ| as large as K, for any fixed K").
- P. van Emde Boas, "Another NP-complete partition problem and the complexity of computing short vectors in a lattice", Report 81-04, Department of Mathematics, University of Amsterdam (1981), Theorem 1 (BOUNDED HOMOGENEOUS LINEAR EQUATION).
