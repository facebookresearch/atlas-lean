# Unrestricted cuts on a closed polyhedron

**Question as posed (TOPP 43).** Can the surface of every closed polyhedron, convex or not, be cut along curves anywhere on the surface (not only along edges) so that it opens into a single connected planar piece without overlap?

Precisely, let $S\subset\mathbb R^3$ be a connected surface without boundary that is the union of finitely many convex polygons, each taken with its interior. It need not be the boundary of a convex body, and it may have any genus. The *intrinsic distance* on $S$ is the [induced length distance](../../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist.md): the infimum of the lengths of the paths on $S$ between two points.

A *cut* of $S$ is a set $K\subset S$ that is the union of finitely many paths of finite length on $S$ and leaves $S\setminus K$ connected. The paths may follow edges and cross the interiors of faces. An *unfolding* of $S$ along $K$ is an injective map $f:S\setminus K\to\mathbb R^2$ such that every point of $S\setminus K$ has a neighbourhood on which $f$ preserves the intrinsic distance. The question asks whether every such $S$ has an unfolding along some cut.

Since $f$ is injective, the unfolded surface does not overlap itself. Its boundary may still touch itself, as in the question on [unfoldings with vertex contacts](unfoldings-with-vertex-contacts.md).

## Depends on

- [Convex polytope](../../part-01/platonic-solids-and-regular-polytopes/convex-polytope.md): a convex polygon is one of dimension two.
- [Topological manifold](../../../../Topology/manifolds-geometric-topology/topological-manifold.md): the surface $S$ is one of dimension two.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): the surface before and after the cut.
- [Induced length distance](../../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist.md): the length of a path and the intrinsic distance.

## Proof depends on

The question does not assume an answer.

## Sources

- [The Open Problems Project, problem 43](https://topp.openproblem.net/p43).
