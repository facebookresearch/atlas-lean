# Unfolding a genus-zero polycube on the square grid

**Question as posed (TOPP 64).** Can a genus-zero solid assembled from cubes joined face to face fail to unfold into a single nonoverlapping planar net if cuts may follow any exposed cube edge? In particular, a grid edge between two coplanar boundary squares is available for cutting.

Here the solid $P$ is the union of the closed unit cubes $x+[0,1]^3$ for $x$ in a polycube $T\subset\mathbb Z^3$. It has genus zero when its boundary $\partial P$ is homeomorphic to the unit sphere in $\mathbb R^3$. The *exposed squares* are the faces of these cubes that belong to only one of them. They cover $\partial P$. For a solid of genus zero, each side of an exposed square, called a *grid edge*, is also a side of exactly one other exposed square, which may lie in the same plane.

A *net* cuts some of the grid edges and places each whole exposed square $Q$ in the plane by an isometry $p_Q$ from its own plane onto $\mathbb R^2$. The cuts and placements must satisfy the following conditions:

- Along each uncut grid edge, the two incident squares remain joined and their placements agree pointwise on the edge.
- The graph with one node per exposed square and an edge for each uncut grid edge is connected.
- The planar interiors of $p_Q(Q)$ and $p_{Q'}(Q')$ are disjoint for every two distinct exposed squares $Q$ and $Q'$. Their boundaries may touch.

The question asks whether some solid $P$ of genus zero has no net.

## Depends on

- [Polycube](../../../../Combinatorics/tilings-board-placements/fixed-polycubes/is-polycube-cells.md): the set $T$ of cells, in dimension three.
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md) and [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md): the surface $\partial P$ and the condition of genus zero.
- [Rigid motions](../../part-01/platonic-solids-and-regular-polytopes/isom.md): the placements in planar coordinates on each square.

## Proof depends on

The question does not assume an answer.

## Sources

- [The Open Problems Project, problem 64](https://topp.openproblem.net/p64).
