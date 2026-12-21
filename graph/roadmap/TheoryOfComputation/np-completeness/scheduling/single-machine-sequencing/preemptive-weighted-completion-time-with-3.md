# PREEMPTIVE SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME WITH RELEASE TIMES is NP-complete

The decision problem PREEMPTIVE SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME WITH RELEASE TIMES belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PREEMPTIVE SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME WITH RELEASE TIMES belongs to NP](part-03/preemptive-weighted-completion-time-with-3-2.md), and [PARTITION reduces to PREEMPTIVE SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME WITH RELEASE TIMES](part-03/partition-dec-poly-many-one-red-preempti.md), a reduction in the direction from PARTITION to this problem. Since PARTITION is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PREEMPTIVE SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME WITH RELEASE TIMES as a decision problem](preemptive-weighted-completion-time-with-2.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PREEMPTIVE SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME WITH RELEASE TIMES belongs to NP](part-03/preemptive-weighted-completion-time-with-3-2.md)
- [PARTITION reduces to PREEMPTIVE SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME WITH RELEASE TIMES](part-03/partition-dec-poly-many-one-red-preempti.md)
- [PARTITION is NP-complete](../../number-and-packing-problems/partition-subset-sum-and-knapsack-problems/partition-problem/partition-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS4] SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME, p. 237, comment ("If there are individual task release times instead of deadline, ... The "preemptive" version of this latter problem is NP-complete in the strong sense [Labetoulle, Lawler, Lenstra, and Rinnooy Kan, 1978]"), and [SS12] PREEMPTIVE SCHEDULING, p. 240 (preemptive schedules).
- J. Labetoulle, E. L. Lawler, J. K. Lenstra, and A. H. G. Rinnooy Kan, "Preemptive scheduling of uniform machines subject to release dates", in *Progress in Combinatorial Optimization* (W. R. Pulleyblank, ed.), Academic Press (1984), 245-261, doi:10.1016/B978-0-12-566780-7.50020-9, Section 4 (`1|rⱼ, pmtn|∑ wⱼCⱼ` is NP-hard, by a reduction from PARTITION, and NP-hard in the strong sense, by a reduction from 3-PARTITION).
