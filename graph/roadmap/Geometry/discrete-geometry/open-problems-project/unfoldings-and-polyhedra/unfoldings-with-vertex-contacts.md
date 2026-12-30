# Unfoldings with vertex contacts

**Question as posed (TOPP 42).** Let $S$ be a connected closed polyhedral surface with simply connected polygonal faces and exactly two faces incident to each edge.

1. Does every such $S$ admit a vertex unfolding?
2. Does every convex polyhedron admit one, taking $S$ to be the boundary of a three-dimensional convex polytope and its facets to be the faces?

A *vertex unfolding* cuts only along edges of $S$ and places each whole face $F$ in the plane by an isometry $p_F$ from its face plane onto $\mathbb R^2$. The cuts and placements must satisfy the following conditions:

- Along each uncut edge, the two incident faces remain joined and their placements agree pointwise on the edge. Faces may also remain joined just at a common vertex $v$ of $S$, even when the incident edges are cut. For each such attachment between faces $F$ and $G$, require $p_F(v)=p_G(v)$.
- The graph with one node per face and an edge for each pair of faces still joined along an edge or at a vertex is connected. A chance contact between unrelated boundary points in the plane does not count as a join.
- The planar interiors of $p_F(F)$ and $p_G(G)$ are disjoint for every two distinct faces $F$ and $G$. Their boundaries may touch.

## Depends on

- [Surface mesh](../../../../ComputerScience/computational-geometry/closed-combinatorial-surface-meshes/mesh.md): the cyclic order of the vertices of each face.
- [Closed surface](../../../../ComputerScience/computational-geometry/closed-combinatorial-surface-meshes/closed-surface.md): the face incidences before cutting, including two faces at each edge. Connectivity of $S$ is required separately.
- [Simple polygons](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md): the boundaries and interiors of the individual faces in the plane.
- [Rigid motions](../../part-01/platonic-solids-and-regular-polytopes/isom.md): the placements in planar coordinates on each face.
- [Convex polytope](../../part-01/platonic-solids-and-regular-polytopes/convex-polytope.md): the solid in the second question only.
- [Face of a convex polytope](../../part-01/platonic-solids-and-regular-polytopes/is-face.md): its facets are its two-dimensional faces.

## Proof depends on

The question does not assume an answer.

## Sources

- [The Open Problems Project, problem 42](https://topp.openproblem.net/p42).
