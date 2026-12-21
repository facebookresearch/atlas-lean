# TOLERANCE GRAPH RECOGNITION is NP-complete

The TOLERANCE GRAPH RECOGNITION decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a graph `G = (V, E)`. Question: is `G` a tolerance graph?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TOLERANCE GRAPH RECOGNITION belongs to NP](part-03/tolerance-graph-recognition-mem-np.md), and [SAT reduces to TOLERANCE GRAPH RECOGNITION](part-03/sat-dec-poly-many-one-red-tolerance-grap.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The TOLERANCE GRAPH RECOGNITION decision problem](tolerance-graph-recognition-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TOLERANCE GRAPH RECOGNITION belongs to NP](part-03/tolerance-graph-recognition-mem-np.md)
- [SAT reduces to TOLERANCE GRAPH RECOGNITION](part-03/sat-dec-poly-many-one-red-tolerance-grap.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- G. B. Mertzios, I. Sau and S. Zaks, "The recognition of tolerance and bounded tolerance graphs", SIAM Journal on Computing 40 (2011), 1234-1257, doi:10.1137/090780328 (arXiv:1001.3251; Section 1: the definition of tolerance graphs used below, and "both recognition problems are NP-complete", membership in NP citing Hayward and Shamir).
