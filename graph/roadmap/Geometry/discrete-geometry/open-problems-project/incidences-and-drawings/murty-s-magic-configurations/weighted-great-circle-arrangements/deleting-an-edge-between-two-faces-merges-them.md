# Deleting an edge that borders two different faces merges them

Let $G$ be a finite undirected graph, loops and parallel edges allowed, with a crossing-free drawing in $\mathbb{R}^2$ as in [Crossing-free drawings of finite multigraphs in the plane](topological-drawings-of-plane-multigraphs.md). Let $a$ be an edge whose two sides lie in two different faces of the drawing. Deleting $a$, with its arc, from the graph and the drawing reduces the number of faces by one and leaves the number of connected components of the graph unchanged.

## Depends on

- [Crossing-free drawings of finite multigraphs in the plane](topological-drawings-of-plane-multigraphs.md)

## Proof depends on

- [Jordan curve separation in the plane](../../../../../../Topology/not-yet-classified/jordan-curve-separation.md)
- [A cut edge is an edge whose deletion increases the number of connected components](../../../../../../GraphTheory/paths-cycles-connectivity/bridges-and-bridgeless-graphs/is-bridge-iff-nat-card-connected-compone.md)

## Sources

- S. Felsner, [*Geometric Graphs and Arrangements*](https://page.math.tu-berlin.de/~felsner/Buch/gga-book.pdf), Vieweg, 2004 (author's copy dated 16 December 2003), §1.3, p. 4, first case of the edge-removal proof of Theorem 1.3. The source reads: "(1) Edge $a$ separates two different faces. Removing $a$ reduces the number of faces by one and leaves the number of components invariant."
