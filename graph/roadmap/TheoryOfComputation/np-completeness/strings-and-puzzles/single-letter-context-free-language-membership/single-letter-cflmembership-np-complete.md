# SINGLE-LETTER CONTEXT-FREE LANGUAGE MEMBERSHIP is NP-complete

The SINGLE-LETTER CONTEXT-FREE LANGUAGE MEMBERSHIP decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Since $K$ is given in binary, the word $0^K$ is not part of the input.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SINGLE-LETTER CONTEXT-FREE LANGUAGE MEMBERSHIP belongs to NP](single-letter-cflmembership-mem-np.md), and [SUBSET SUM reduces to SINGLE-LETTER CONTEXT-FREE LANGUAGE MEMBERSHIP](subset-sum-dec-poly-many-one-red-single.md), a reduction in the direction from SUBSET SUM to this problem. Since SUBSET SUM is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SINGLE-LETTER CONTEXT-FREE LANGUAGE MEMBERSHIP as a decision problem](single-letter-cflmembership-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SINGLE-LETTER CONTEXT-FREE LANGUAGE MEMBERSHIP belongs to NP](single-letter-cflmembership-mem-np.md)
- [SUBSET SUM reduces to SINGLE-LETTER CONTEXT-FREE LANGUAGE MEMBERSHIP](subset-sum-dec-poly-many-one-red-single.md)
- [SUBSET-SUM is NP-complete](../../number-and-packing-problems/partition-subset-sum-and-knapsack-problems/subset-sum/part-06/subset-sum-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 4 (1983), 87-100, doi:10.1016/0196-6774(83)90038-X, problem [2] SINGLE-LETTER CONTEXT-FREE LANGUAGE MEMBERSHIP (reference: Huynh at FOCS-82; transformation from SUBSET SUM).
- D. T. Huynh, "Deciding the inequivalence of context-free grammars with 1-letter terminal alphabet is Σ₂ᵖ-complete", Proc. 23rd Annual Symposium on Foundations of Computer Science (1982), 21-31, doi:10.1109/SFCS.1982.65, and Theoretical Computer Science 33 (1984), 305-326, doi:10.1016/0304-3975(84)90092-6.
