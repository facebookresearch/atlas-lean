# Alternating edge orientations on polyhedral maps

**Theorem (Mohar’s Corollary 2.3).** Let $G$ be a finite connected graph with a 2-cell embedding in the sphere, meaning that every complementary face is an open disk. Loops and parallel edges are allowed. Let $R(G)$ be the graph on the odd-degree vertices of $G$ in which two distinct vertices are adjacent exactly when they occur on a common facial walk. Then $G$ admits an NS-orientation if and only if $R(G)$ has a perfect matching: a set of edges meeting each vertex of $R(G)$ exactly once. If $R(G)$ has no vertices, the empty matching is perfect.

For a plane map, use its embedding in the sphere obtained by adding the point at infinity to the unbounded face. The criterion therefore answers TOPP 32 for 3-connected planar graphs in their spherical embeddings; 3-connectivity is not needed for the theorem.

## Depends on

- [Embedding in the sphere](../../../../GraphTheory/planar-graphs-and-minors/planar-graphs-of-positive-combinatorial-curvatur/is-spherical.md): the embedding that supplies the vertex rotations and facial walks.
- [NS-orientation of a spherical map](ns-orientation-of-a-spherical-map.md): the orientation condition on $G$.
- [Cofaciality graph of odd-degree vertices](odd-vertex-cofaciality-graph.md): the graph $R(G)$ whose perfect matching is tested.

## Proof depends on

- [Even facial parity of exceptional transitions](even-facial-parity-of-exceptional-transitions.md): each face has an even number of exceptional corners to pair.
- [Face two-coloring of Eulerian spherical maps](face-two-coloring-of-eulerian-spherical-maps.md): the augmented map can be oriented by directing its two face colors in opposite senses.
- The disk-arc fact: an even number of distinct boundary positions in a disk, paired consecutively in their cyclic order, can be joined by disjoint arcs with interiors in the open disk.

## Proof sketch

Given an NS-orientation, mark the unique exceptional corner at each odd-degree vertex. Each facial walk contains an even number of marks, so pair its marked occurrences consecutively in their boundary order. Every odd-degree vertex contributes exactly one mark, and each pair lies on a common facial walk. The pairs over all faces thus form a perfect matching of $R(G)$.

Conversely, given a perfect matching, choose a common face and one boundary occurrence of each endpoint for every matched pair. Each face receives an even number of selected occurrences. Re-pair the selected occurrences within each face consecutively in boundary order, starting anywhere on that walk. The new pairs need not be the original matching edges. Draw one new edge for each new pair, using disjoint arcs inside the face disk. This splits the face disks into disks and adds exactly one edge end at each odd-degree vertex and none elsewhere, giving an Eulerian spherical map.

Two-color the faces of the augmented map. Direct the facial walks of one color clockwise and those of the other color counterclockwise, relative to a fixed orientation of the sphere. The two faces along each edge now prescribe the same edge direction, and at each corner one edge end is incoming and the other outgoing. Delete the added edges. At each originally odd-degree vertex, the two ends flanking the removed end now form its unique exceptional transition; all other transitions still alternate. If the original degree was one, the surviving end forms the sole cyclic transition with itself.

## Sources

- Bojan Mohar, [Bar-Magnet Polyhedra and NS-Orientations of Maps](https://doi.org/10.1007/s00454-005-1223-x), *Discrete & Computational Geometry* 35 (2006), §2, Corollary 2.3 (p. 484); see also Theorem 2.2 and its proof (pp. 483–484).
- Erik D. Demaine, Joseph S. B. Mitchell, and Joseph O’Rourke, [The Open Problems Project, Problem 32: Bar-Magnet Polyhedra](https://topp.openproblem.net/p32) (entry revised 2004), Statement and Partial and Related Results.
