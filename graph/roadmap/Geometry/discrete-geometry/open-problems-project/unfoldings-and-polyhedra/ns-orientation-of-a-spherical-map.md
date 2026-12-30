# NS-orientation of a spherical map

Let $G$ be a finite connected graph with a 2-cell embedding in the sphere. At each vertex, use the cyclic order of incident edge ends supplied by the embedding. The degree counts edge ends, so a loop contributes two. An orientation makes one end of each edge outgoing and the other incoming, including for a loop.

A transition is the corner from an edge end to its successor in the cyclic order, including the last-to-first corner. A transition is **exceptional** if both ends are incoming or both are outgoing. An **NS-orientation** is an orientation with no exceptional transitions at any even-degree vertex and exactly one at each odd-degree vertex. At degree zero there are no transitions. At degree one the only end is its own successor and gives one exceptional transition. Reversing the cyclic order does not change whether the condition holds.

## Depends on

- [Rotation system](../../../../GraphTheory/planar-graphs-and-minors/planar-graphs-of-positive-combinatorial-curvatur/is-rotation-system.md): the cyclic order of edge ends at each vertex.
- [Embedding in the sphere](../../../../GraphTheory/planar-graphs-and-minors/planar-graphs-of-positive-combinatorial-curvatur/is-spherical.md): the embedding that induces those orders.

## Sources

- Bojan Mohar, [Bar-Magnet Polyhedra and NS-Orientations of Maps](https://doi.org/10.1007/s00454-005-1223-x), *Discrete & Computational Geometry* 35 (2006), §1, definition of NS-orientation and exceptional transition (pp. 481–482).
