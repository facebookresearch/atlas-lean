# Face two-coloring of Eulerian spherical maps

Let $G$ be a finite connected graph with a 2-cell embedding in the sphere. Assume $G$ is Eulerian, meaning every vertex has even degree, with each loop counted twice. Then the faces can be assigned colors from a two-element set so that the face incidences on the two sides of every edge have different colors. There is no requirement to use both colors; if $G$ has no edges the condition is vacuous.

## Depends on

- [Embedding in the sphere](../../../../GraphTheory/planar-graphs-and-minors/planar-graphs-of-positive-combinatorial-curvatur/is-spherical.md): the faces and the two face incidences of each edge.

## Proof depends on

- Spherical duality: place a dual vertex in each face and draw a dual edge crossing each original edge once, with endpoints in the faces on its two sides. A shared face on both sides gives a dual loop.
- The Jordan curve theorem on the sphere, and degree-sum parity: edges with exactly one endpoint in a vertex subset are even in number when all degrees are even.
- The bipartiteness criterion by absence of odd cycles, counting a loop as a cycle of length one.

## Proof sketch

An embedded simple cycle of the dual, including a loop or a cycle of length two, separates the sphere into two sides. Its crossings with $G$ are precisely the edges with one endpoint on each side. The sum of the degrees on one side counts internal edges twice and crossing edges once, so there are an even number of crossings. The dual cycle is therefore even. This makes the dual bipartite, and coloring its vertices gives the desired face coloring.

## Sources

- Bojan Mohar, [Bar-Magnet Polyhedra and NS-Orientations of Maps](https://doi.org/10.1007/s00454-005-1223-x), *Discrete & Computational Geometry* 35 (2006), §2, dual map and Eulerian map definitions (p. 483); face two-colorability of Eulerian maps on simply connected surfaces, invoked in the proof of Corollary 2.3 (p. 484).
