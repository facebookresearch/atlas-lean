# CONSTRUCTIVE COALITIONAL WEIGHTED MANIPULATION for Borda with three candidates is NP-complete

The CONSTRUCTIVE COALITIONAL WEIGHTED MANIPULATION for Borda with three candidates decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONSTRUCTIVE COALITIONAL WEIGHTED MANIPULATION for Borda with three candidates belongs to NP](coalitional-manipulation-borda-mem-np.md), and [PARTITION reduces to CONSTRUCTIVE COALITIONAL WEIGHTED MANIPULATION for Borda with three candidates](partition-dec-poly-many-one-red-coalitio.md), a reduction in the direction from PARTITION to this problem. Since PARTITION is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CONSTRUCTIVE COALITIONAL WEIGHTED MANIPULATION for Borda with three candidates as a decision problem](coalitional-manipulation-borda-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONSTRUCTIVE COALITIONAL WEIGHTED MANIPULATION for Borda with three candidates belongs to NP](coalitional-manipulation-borda-mem-np.md)
- [PARTITION reduces to CONSTRUCTIVE COALITIONAL WEIGHTED MANIPULATION for Borda with three candidates](partition-dec-poly-many-one-red-coalitio.md)
- [PARTITION is NP-complete](../../../number-and-packing-problems/partition-subset-sum-and-knapsack-problems/partition-problem/partition-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- V. Conitzer, T. Sandholm and J. Lang, "When are elections with few candidates hard to manipulate?", Journal of the ACM 54(3) (2007), Article 14, doi:10.1145/1236457.1236461, Definition 1, Theorem 6 and Corollary 1 (reduction from PARTITION).
