# CAPACITY ASSIGNMENT is NP-complete

The CAPACITY ASSIGNMENT decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CAPACITY ASSIGNMENT belongs to NP](capacity-assignment-mem-np.md), and [SUBSET SUM reduces to CAPACITY ASSIGNMENT](subset-sum-dec-poly-many-one-red-capacit.md), a reduction in the direction from SUBSET SUM to this problem. Since SUBSET SUM is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CAPACITY ASSIGNMENT as a decision problem](capacity-assignment-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CAPACITY ASSIGNMENT belongs to NP](capacity-assignment-mem-np.md)
- [SUBSET SUM reduces to CAPACITY ASSIGNMENT](subset-sum-dec-poly-many-one-red-capacit.md)
- [SUBSET-SUM is NP-complete](../partition-subset-sum-and-knapsack-problems/subset-sum/part-06/subset-sum-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR7] CAPACITY ASSIGNMENT (p. 227; transformation from SUBSET SUM), credited there to [Van Sickle and Chandy, 1977], "The complexity of computer network design problems", listed in the book's bibliography as an unpublished manuscript.
