# Fixed-vertex flip connectivity for regular triangulations

Let $A\subset\mathbb R^d$ be a finite point configuration. The graph of regular triangulations of $A$ whose vertex set is exactly $A$, with adjacency given by a geometric bistellar flip, is connected. In particular, a path between two such triangulations never inserts or deletes a vertex and all its intermediate triangulations are regular.

## Expansion

Statement prerequisites:

- A regular triangulation is induced by lifting the sites to assigned heights and projecting the lower faces of their lifted convex hull. In this statement the projection must be a triangulation that uses every site of $A$.
- A geometric bistellar flip replaces one local triangulation by the other on the same circuit, with the link required for the replacement; see Section 2 of the cited paper.

Proof prerequisites:

- Pournin and Liebling, Theorem 8: two regular triangulations can be connected by a flip path preserving all their common faces. Corollary 9 applies this to their common vertices.

## Remarks

The restriction to regular triangulations is essential to the scope of the theorem. It does not answer either of the [questions about the full three-dimensional flip graph](full-tetrahedral-flip-graph/README.md).

## Sources

- Lionel Pournin and Thomas M. Liebling, [“Constrained paths in the flip-graph of regular triangulations”](https://doi.org/10.1016/j.comgeo.2006.07.001), *Computational Geometry* 37 (2007), no. 2, 134–140, Section 2 (definitions) and Section 3 (Theorem 8 and Corollary 9). [Accepted article](https://infoscience.epfl.ch/server/api/core/bitstreams/ee443798-e42a-4e03-b317-9c7bc7d252a5/content).
