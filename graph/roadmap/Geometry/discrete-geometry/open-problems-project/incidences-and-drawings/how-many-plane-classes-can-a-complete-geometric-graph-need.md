# How many plane classes can a complete geometric graph need?

**Question as posed (TOPP 75).** For $n\ge 2$, let $P$ range over the $n$-point sets in the plane with no three collinear. On each fixed $P$, color the segments joining all pairs of points so that any two properly crossing segments have distinct colors, and use as few colors as possible. How large can this minimum be as $P$ varies? In symbols, the question asks for

$$\max_{|P|=n}\chi(X(P)),$$

where $X(P)$ is the proper-crossing conflict graph. Each color class is a plane subgraph. The drawing is fixed before the colors are chosen, unlike geometric thickness of an abstract graph. Classes do not have to be connected, acyclic, or spanning. Thus [a counterexample to plane spanning tree partitions](../../part-04/partitioning-complete-geometric-graphs-into-plan/plane-spanning-tree-partition-refuted.md) does not by itself give the same lower bound for unrestricted classes.

## Depends on

- [The proper-crossing conflict graph of a complete geometric graph](proper-crossing-conflict-graph.md)

## Proof depends on

The question does not assume an answer.

## Remarks

- In [convex position](plane-partition-number-in-convex-position.md) with an even number $n\ge4$ of points, the minimum is exactly $n/2$. This gives a lower bound for the maximum, not an upper bound for an arbitrary drawing. The [crossing-family argument](convex-crossing-family-lower-bound.md) gives the direct lower bound $\lfloor n/2\rfloor$.
- For arbitrary point sets, [the sublinear-saving bound](sublinear-saving-for-plane-edge-partitions.md) applies without a density hypothesis. The [fixed-proportion bound](plane-partitions-for-dense-point-sets/dense-plane-partition-theorem.md) assumes a dense point set.
- Status (2026-12-11): the TOPP entry, last revised 1 April 2010, lists the question as open, records the Bose–Hurtado–Rivera-Campo–Wood bound $n-\sqrt{n/12}$, and reports the conjectured upper bound $(1-\epsilon)n$ for some absolute $\epsilon>0$. Bose et al. ask for such a constant in Problem 16; Dumitrescu and Pach answer the related question for dense point sets. The bounds cited here do not settle the unrestricted question.

## Sources

- [The Open Problems Project, problem 75](https://topp.openproblem.net/p75) (entry revised 1 April 2010), the fixed-drawing question, reported status and bounds.
- P. Bose, F. Hurtado, E. Rivera-Campo, and D. R. Wood, [*Partitions of complete geometric graphs into plane trees*](https://doi.org/10.1016/j.comgeo.2005.08.006), Computational Geometry 34 (2006), 116–125; [author copy](https://dccg.upc.edu/people/ferran/GeometricTreePartitionRevisedFinal.pdf), §4, Corollary 15, Problem 16 and the distinction from geometric thickness.
- A. Dumitrescu and J. Pach, [*Partitioning Complete Geometric Graphs on Dense Point Sets into Plane Subgraphs*](https://doi.org/10.4230/LIPIcs.GD.2024.9), GD 2024, Problem 1 and Theorem 2 (p. 9:2).
