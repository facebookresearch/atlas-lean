# Occupied unbounded regions save classes in a plane-tree partition

Let $P$ be a set of $n$ planar sites in general position. Suppose an arrangement of $p\geq1$ pairwise nonparallel lines has at least one site of $P$ in every open unbounded region. Then the complete geometric graph on $P$ has an edge partition into at most $n-p$ plane trees. These trees need not span $P$, and sites not chosen as representatives may lie on arrangement lines or in bounded regions.

## Depends on

- [The proper-crossing conflict graph of a complete geometric graph](../proper-crossing-conflict-graph.md), for general position and the meaning of a plane subgraph.
- Trees, and open unbounded regions of an arrangement of lines.

## Proof depends on

- [One representative per unbounded region gives a double-star partition](unbounded-region-double-star-partition.md). Choose one site in each open unbounded region and partition their induced complete graph into $p$ plane double stars on the $2p$ representatives.
- Add one star for each of the $n-2p$ remaining sites. Assign an edge from such a site to a representative to the star of the remaining site; assign an edge with two remaining endpoints to the earlier one in a fixed order. These parts are plane trees and leave the edges between representatives unchanged. The count is $p+(n-2p)=n-p$.

## Sources

- P. Bose, F. Hurtado, E. Rivera-Campo, and D. R. Wood, [*Partitions of complete geometric graphs into plane trees*](https://doi.org/10.1016/j.comgeo.2005.08.006), *Computational Geometry* 34 (2006), 116–125. Theorem 13 ([author copy](https://dccg.upc.edu/people/ferran/GeometricTreePartitionRevisedFinal.pdf), pp. 12–13).
