# RECOGNITION OF TRIANGLE GRAPHS (PI* GRAPHS) is NP-complete

The RECOGNITION OF TRIANGLE GRAPHS (PI* GRAPHS) decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a graph $G = (V, E)$. Question: is $G$ a [triangle graph](is-triangle-graph.md) (a PI* graph)? That is, can each vertex $v$ be assigned the convex hull of a closed interval on the line $y = 1$ and a closed interval on the line $y = 0$, at least one of the two a single point (both may be, giving a segment), so that two distinct vertices are adjacent exactly when their regions intersect?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RECOGNITION OF TRIANGLE GRAPHS (PI* GRAPHS) belongs to NP](part-03/triangle-graph-recognition-mem-np.md), and [SAT reduces to RECOGNITION OF TRIANGLE GRAPHS (PI* GRAPHS)](part-03/sat-dec-poly-many-one-red-triangle-graph.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The RECOGNITION OF TRIANGLE GRAPHS (PI* GRAPHS) decision problem](triangle-graph-recognition-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RECOGNITION OF TRIANGLE GRAPHS (PI* GRAPHS) belongs to NP](part-03/triangle-graph-recognition-mem-np.md)
- [SAT reduces to RECOGNITION OF TRIANGLE GRAPHS (PI* GRAPHS)](part-03/sat-dec-poly-many-one-red-triangle-graph.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- G. B. Mertzios, "The recognition of triangle graphs", Theoretical Computer Science 438 (2012), 34-47, doi:10.1016/j.tcs.2012.02.042.
- conference version in STACS 2011, LIPIcs 9, 591-602, doi:10.4230/LIPIcs.STACS.2011.591.
- ISGCI, class "PI*" (gc_290), problem Recognition.
