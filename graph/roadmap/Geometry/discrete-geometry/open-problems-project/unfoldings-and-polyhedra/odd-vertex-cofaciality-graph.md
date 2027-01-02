# Cofaciality graph of odd-degree vertices

Let $G$ be a finite connected graph with a 2-cell embedding in the sphere. A **facial walk** traces the boundary of a face; it may repeat a vertex or an edge. To trace a positive-length facial walk, fix an orientation of the sphere. After traversing an edge, depart along the next edge end in clockwise order after the arrival end, and continue until the initial directed traversal recurs. Treat the two ends of a loop as distinct edge ends.

The **cofaciality graph** $R(G)$ has as vertices exactly the vertices of odd degree in $G$, counting both ends of each loop. Two distinct vertices of $R(G)$ are adjacent if and only if they both occur on at least one facial walk of $G$. This is a simple graph: multiple common faces or repeated occurrences do not add further edges. In particular, $R(G)$ is empty when $G$ has no odd-degree vertices.

## Depends on

- [Embedding in the sphere](../../../../GraphTheory/planar-graphs-and-minors/planar-graphs-of-positive-combinatorial-curvatur/is-spherical.md): faces and their boundary walks.
- [Rotation system](../../../../GraphTheory/planar-graphs-and-minors/planar-graphs-of-positive-combinatorial-curvatur/is-rotation-system.md): the successor rule for tracing the facial walks.

## Sources

- Bojan Mohar, [Bar-Magnet Polyhedra and NS-Orientations of Maps](https://doi.org/10.1007/s00454-005-1223-x), *Discrete & Computational Geometry* 35 (2006), §2, facial walks (pp. 482–483) and the definition of the cofaciality graph immediately before Theorem 2.2 (p. 483).
