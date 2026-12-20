# TOTAL DISCREPANCY is NP-complete

The TOTAL DISCREPANCY decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TOTAL DISCREPANCY belongs to NP](total-discrepancy-mem-np.md), and [SAT reduces to TOTAL DISCREPANCY](sat-dec-poly-many-one-red-total-discrepa.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The TOTAL DISCREPANCY decision problem](total-discrepancy-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TOTAL DISCREPANCY belongs to NP](total-discrepancy-mem-np.md)
- [SAT reduces to TOTAL DISCREPANCY](sat-dec-poly-many-one-red-total-discrepa.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey, R. E. Tarjan, and G. T. Wilfong, "One-processor scheduling with symmetric earliness and tardiness penalties", Mathematics of Operations Research 13 (1988), 330-348, doi:10.1287/moor.13.2.330 (Section 2.1, the Total Discrepancy decision problem is NP-complete).
- technical report version: "One-processor scheduling of tasks with preferred starting times", Princeton University CS-TR-049-86 (1986).
