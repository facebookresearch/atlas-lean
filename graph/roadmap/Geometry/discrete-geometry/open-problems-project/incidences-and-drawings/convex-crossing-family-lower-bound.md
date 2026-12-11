# A crossing-family lower bound from convex point sets

Let $P$ be $n\ge 2$ points in convex position with no three collinear. Its complete geometric graph contains a crossing family of size $k=\lfloor n/2\rfloor$. Hence every partition of its edges into plane subgraphs has at least $k$ classes. In particular, the worst case over all $n$-point sets needs at least $k$ colors.

## Depends on

- [The proper-crossing conflict graph of a complete geometric graph](proper-crossing-conflict-graph.md).
- [Sets containing a convex $n$-gon](../../part-01/convex-and-general-position-of-point-sets/has-convex-ngon.md), applied with the entire $n$-point set as the convex independent subset.
- [Convex polygons](../../part-01/convex-and-general-position-of-point-sets/is-convex-polygon.md), including the cyclic boundary order.

## Proof depends on

List the vertices in cyclic order as $p_0,\ldots,p_{n-1}$ and take the $k$ segments $p_i p_{i+k}$ for $0\le i<k$. For $i<j<k$, the endpoints occur in the order $i,j,i+k,j+k$. The two segments are the diagonals of that convex quadrilateral, so they cross in their interiors. The segments are a clique in the conflict graph and must all have different colors. For $n=2$ the family consists of the single edge.

## Sources

- T. Antić, M. Balko, and B. Vogtenhuber, [*Crossing and Non-Crossing Families*](https://doi.org/10.4230/LIPIcs.GD.2025.19), GD 2025, §1, the crossing family of size $\lfloor n/2\rfloor$ in convex position.
- P. Bose, F. Hurtado, E. Rivera-Campo, and D. R. Wood, [*Partitions of complete geometric graphs into plane trees*](https://doi.org/10.1016/j.comgeo.2005.08.006), *Computational Geometry* 34 (2006), 116–125; [author copy](https://dccg.upc.edu/people/ferran/GeometricTreePartitionRevisedFinal.pdf), §4 immediately after Problem 16 (the lower bound on plane classes from $\lfloor n/2\rfloor$ pairwise crossing edges); see also §2, proof of Lemma 4 for the even convex case.
- [The Open Problems Project, problem 75](https://topp.openproblem.net/p75), the original coloring problem.
