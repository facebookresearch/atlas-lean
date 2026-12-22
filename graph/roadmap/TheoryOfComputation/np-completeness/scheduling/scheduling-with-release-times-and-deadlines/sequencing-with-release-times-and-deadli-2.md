# SEQUENCING WITH RELEASE TIMES AND DEADLINES, TWO VALUES EACH is NP-complete

The decision problem SEQUENCING WITH RELEASE TIMES AND DEADLINES, TWO VALUES EACH belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SEQUENCING WITH RELEASE TIMES AND DEADLINES belongs to NP with two release times and two deadlines](sequencing-with-release-times-and-deadli-2-2.md), and [PARTITION reduces to SEQUENCING WITH RELEASE TIMES AND DEADLINES with two release times and two deadlines](partition-dec-poly-many-one-red-sequenci.md), a reduction in the direction from PARTITION to this problem. Since PARTITION is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SEQUENCING WITH RELEASE TIMES AND DEADLINES, TWO VALUES EACH as a decision problem](sequencing-with-release-times-and-deadli.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SEQUENCING WITH RELEASE TIMES AND DEADLINES belongs to NP with two release times and two deadlines](sequencing-with-release-times-and-deadli-2-2.md)
- [PARTITION reduces to SEQUENCING WITH RELEASE TIMES AND DEADLINES with two release times and two deadlines](partition-dec-poly-many-one-red-sequenci.md)
- [PARTITION is NP-complete](../../number-and-packing-problems/partition-subset-sum-and-knapsack-problems/partition-problem/partition-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS1] SEQUENCING WITH RELEASE TIMES AND DEADLINES, p. 236, comment: the problem "remains NP-complete (in the ordinary sense) even when each [of `r(t)` and `d(t)`] can take on only two values" (no citation is given), and Theorem 3.8, pp. 70-71, whose transformation from PARTITION to SEQUENCING WITHIN INTERVALS uses only the release times `0` and `⌈B/2⌉` and the deadlines `⌈(B+1)/2⌉` and `B + 1`.
