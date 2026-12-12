# A crossing family saves classes in a plane-tree partition

Let $P$ be $n\geq2$ planar points in general position. If their complete geometric graph contains $p\geq1$ pairwise properly crossing edges, then its edges can be partitioned into at most $n-p$ plane trees. A plane tree is a connected acyclic plane subgraph, not necessarily spanning. In particular, $n-p$ is an upper bound on the number of crossing-free colors needed on this drawing.

## Depends on

- [The proper-crossing conflict graph of a complete geometric graph](../proper-crossing-conflict-graph.md), for crossing families and the interpretation of color classes.
- Trees, with no requirement that each part contain every vertex.

## Proof depends on

- [A crossing family puts an endpoint in each unbounded region](crossing-family-occupies-unbounded-regions.md). Use the $p$ perturbed supporting lines as the arrangement and the distinct endpoints as representatives.
- [Occupied unbounded regions save classes in a plane-tree partition](occupied-regions-plane-tree-partition.md). The representatives supply $p$ double stars and the other sites supply at most $n-2p$ ordinary stars, giving $n-p$ parts. The fact that crossing edges need different colors gives only a lower bound and cannot substitute for this construction.

## Sources

- P. Bose, F. Hurtado, E. Rivera-Campo, and D. R. Wood, [*Partitions of complete geometric graphs into plane trees*](https://doi.org/10.1016/j.comgeo.2005.08.006), *Computational Geometry* 34 (2006), 116–125. Lemma 14 ([author copy](https://dccg.upc.edu/people/ferran/GeometricTreePartitionRevisedFinal.pdf), p. 13), using Theorems 9 and 13.
- A. Dumitrescu and J. Pach, [*Partitioning Complete Geometric Graphs on Dense Point Sets into Plane Subgraphs*](https://doi.org/10.4230/LIPIcs.GD.2024.9), GD 2024, Lemma 5, the partition implication.
