# Euler's formula for connected plane multigraphs

Let $G$ be a finite connected undirected graph with at least one vertex, and with loops and parallel edges allowed. Fix a crossing-free drawing of $G$ in $\mathbb{R}^2$ by simple arcs and, for loops, simple closed curves. Let $v$ and $e$ be the numbers of vertices and edges of $G$, counting each loop and each parallel edge as one edge. Let $f$ be the number of connected components of the complement of the drawing, including the unbounded component. Then

$$
v-e+f=2.
$$

## Depends on

- [Crossing-free drawings of finite multigraphs in the plane](topological-drawings-of-plane-multigraphs.md)

## Proof depends on

- [Jordan curve separation in the plane](../../../../../../Topology/not-yet-classified/jordan-curve-separation.md)
- [A cut edge is an edge whose deletion increases the number of connected components](../../../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/bridges-and-bridgeless-graphs/is-bridge-iff-nat-card-connected-compone.md)

## Expansion

Extract the edge-removal facts in Felsner's proof for topological drawings, including loops and parallel edges: deleting an edge incident to two distinct faces merges those faces without changing the number of graph components; deleting an edge with the same face on both sides increases the number of graph components by one without changing the face count. Record the base case that a plane drawing consisting of finitely many vertices and no edges has one face.

## Sources

- S. Felsner, [*Geometric Graphs and Arrangements*](https://page.math.tu-berlin.de/~felsner/Buch/gga-book.pdf), Vieweg, 2004 (author's copy dated 16 December 2003), §1.3, pp. 3–4, Theorem 1.3, both cases of the edge-removal proof, and the remark following it allowing loops and multiple edges.
- J. Morris, [*Combinatorics*](https://deductivepress.ca/math3860/3860textbook.pdf), version 2.1.5, September 2025, Theorem 15.2.1 (p. 168) for Euler's formula explicitly including multigraphs with or without loops; Definitions 15.1.1 and 15.1.5 (pp. 163–164) for the embedding and its faces.
