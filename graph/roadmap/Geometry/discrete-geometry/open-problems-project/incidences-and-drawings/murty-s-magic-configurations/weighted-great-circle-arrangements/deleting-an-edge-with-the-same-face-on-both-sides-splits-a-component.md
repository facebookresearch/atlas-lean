# Deleting an edge with the same face on both sides adds a component

Let $G$ be a finite undirected graph, loops and parallel edges allowed, with a crossing-free drawing in $\mathbb{R}^2$ as in [Crossing-free drawings of finite multigraphs in the plane](topological-drawings-of-plane-multigraphs.md). Let $a$ be an edge that is incident to the same face on both sides. Deleting $a$, with its arc, from the graph and the drawing increases the number of connected components of the graph by one and leaves the number of faces unchanged.

## Depends on

- [Crossing-free drawings of finite multigraphs in the plane](topological-drawings-of-plane-multigraphs.md)

## Proof depends on

- [Jordan curve separation in the plane](../../../../../../Topology/not-yet-classified/jordan-curve-separation.md): the source's footnote attributes the statement to the Jordan curve theorem.
- [A cut edge is an edge whose deletion increases the number of connected components](../../../../../../GraphTheory/paths-cycles-connectivity/bridges-and-bridgeless-graphs/is-bridge-iff-nat-card-connected-compone.md)

## Sources

- S. Felsner, [*Geometric Graphs and Arrangements*](https://page.math.tu-berlin.de/~felsner/Buch/gga-book.pdf), Vieweg, 2004 (author's copy dated 16 December 2003), §1.3, p. 4, second case of the edge-removal proof of Theorem 1.3 and its footnote. The source reads: "(2) Edge $a$ is incident to the same face on both sides. Removing $a$ increases the number of components by one and leaves the number of faces invariant", with the footnote "This innocent statement is based on the Jordan Curve Theorem."
