# Schlegel diagram of a convex 3-polytope

Let $P \subset \mathbb{R}^3$ be a convex polytope with nonempty interior. Its graph has a crossing-free straight-line drawing in the plane of some two-dimensional face $F$ of $P$, obtained by central projection from a point strictly beyond $F$ and strictly on the interior side of the supporting plane of every other facet of $P$. This drawing (a Schlegel diagram) has the following properties:

- The faces of the drawing correspond bijectively to the two-dimensional faces of $P$, with the unbounded face corresponding to $F$. The boundary of each region is the drawn boundary cycle of the corresponding face of $P$.
- Give $\partial P$ its boundary orientation. The counterclockwise orders of the incident edges in the drawing either agree with the cyclic orders on $\partial P$ at every vertex or reverse them at every vertex.

## Depends on

- [Convex polytope](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/convex-polytope.md): the polytope $P$.
- [Faces of a convex polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces.md): the polygons on $\partial P$.
- [The graph of a polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/graph.md): the vertices and edges to draw.
- [Straight-line planar embedding](../../../../GraphTheory/planar-graphs-and-minors/universal-point-sets-for-planar-graphs/is-straight-line-planar-embedding.md): the drawing by segments.
- [Face size in a graph embedding](../../../discrete-geometry/open-problems-project/incidences-and-drawings/face-size-in-a-graph-embedding.md): faces as components of the complement of the drawing.
- [Rotation system](../../../../GraphTheory/planar-graphs-and-minors/planar-graphs-of-positive-combinatorial-curvatur/is-rotation-system.md): the family of cyclic orders at the vertices.

## Proof depends on

- [Balinski's theorem](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/balinski.md): the graph is 3-connected, as required for Whitney's theorem.

## Expansion

Specify the projection from beyond one face that gives a plane embedding. Link the radial embedding of the boundary graph on the sphere and Whitney's uniqueness theorem for 3-connected planar graphs in terms of facial cycles and vertex orders.

## Sources

- I. Pak, [*Lectures on Discrete and Polyhedral Geometry*](https://www.math.ucla.edu/~pak/geompol8.pdf), lecture notes, 20 April 2010, §11.4, pp. 104–105, construction after Theorem 11.7 and Figure 11.4 (projection through the face chosen as the outer face); §25.1, p. 241, proof of Theorem 25.1 (radial projection of edges and faces); §8.4, p. 77, Theorem 8.8 (connectivity).
- J. Erickson, [*Tutte’s Spring Embedding Theorem*](https://jeffe.cs.illinois.edu/teaching/comptop/2023/notes/12-spring-embedding.pdf), *One-Dimensional Computational Topology*, University of Illinois, Spring 2023, §12.1, p. 2 (invariance of facial cycles), and §12.6, pp. 8–9, Whitney's lemma and theorem (the successor permutation is the same or its inverse, not a separate choice at each vertex) and the convex embedding theorem.
