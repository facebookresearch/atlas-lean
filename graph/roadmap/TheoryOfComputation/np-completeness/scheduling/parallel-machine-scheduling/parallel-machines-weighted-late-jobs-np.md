# IDENTICAL PARALLEL MACHINES, WEIGHTED NUMBER OF LATE JOBS is NP-complete

For every natural number $m_0 \ge 1$, the decision problem IDENTICAL PARALLEL MACHINES, WEIGHTED NUMBER OF LATE JOBS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [IDENTICAL PARALLEL MACHINE SCHEDULING, weighted number of late jobs (`Pm||Σw_iU_i`), belongs to NP for every fixed number `m ≥ 1` of machines](part-01/parallel-machines-weighted-late-jobs-mem.md), and [PARTITION reduces to IDENTICAL PARALLEL MACHINE SCHEDULING, weighted number of late jobs (`Pm||Σw_iU_i`), for every fixed number `m ≥ 1` of machines](part-01/partition-dec-poly-many-one-red-parallel.md), a reduction in the direction from PARTITION to this problem. Since PARTITION is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [IDENTICAL PARALLEL MACHINES, WEIGHTED NUMBER OF LATE JOBS as a decision problem](parallel-machines-weighted-late-jobs-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [IDENTICAL PARALLEL MACHINE SCHEDULING, weighted number of late jobs (`Pm||Σw_iU_i`), belongs to NP for every fixed number `m ≥ 1` of machines](part-01/parallel-machines-weighted-late-jobs-mem.md)
- [PARTITION reduces to IDENTICAL PARALLEL MACHINE SCHEDULING, weighted number of late jobs (`Pm||Σw_iU_i`), for every fixed number `m ≥ 1` of machines](part-01/partition-dec-poly-many-one-red-parallel.md)
- [PARTITION is NP-complete](../../number-and-packing-problems/partition-subset-sum-and-knapsack-problems/partition-problem/partition-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS3] SEQUENCING TO MINIMIZE TARDY TASK WEIGHT (the one-machine case, transformation from PARTITION credited to Karp (1972)).
- R. M. Karp, "Reducibility among combinatorial problems", in *Complexity of Computer Computations*, Plenum Press (1972), 85-103, doi:10.1007/978-1-4684-2001-2_9.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, class "Multiprocessor task problems with parallel processors" (`Pm||Σw_iU_i` maximal pseudopolynomially solvable, citing Lawler, Lenstra, Rinnooy Kan and Shmoys (1989)).
- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 1 (notation).
