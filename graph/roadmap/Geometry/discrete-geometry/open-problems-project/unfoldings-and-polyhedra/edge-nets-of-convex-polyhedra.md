# Edge nets of convex polyhedra

**Question as posed (TOPP 9).** Does every convex polyhedron in $\mathbb{R}^3$ have a set of edges that can be cut so that the remaining surface unfolds isometrically into the plane as one connected piece forming a non-overlapping simple polygon?

The page takes the polyhedron to be a [full-dimensional](../../part-01/platonic-solids-and-regular-polytopes/is-full-dim.md) [convex polytope](../../part-01/platonic-solids-and-regular-polytopes/convex-polytope.md) $P\subset\mathbb R^3$. Its facets and its edges are its [faces](../../part-01/platonic-solids-and-regular-polytopes/is-face.md) of dimension two and one. Choose a set $E$ of edges of $P$ to cut. The *cut surface* $D$ is made of separate copies of the facets. For each edge of $P$ outside $E$, the two facets that contain it are glued point for point along it, and no other points are glued. So the cuts run along whole edges, and no cut crosses the interior of a facet.

An *edge unfolding* of $P$ along $E$ is a continuous injective map $f:D\to\mathbb R^2$ that is isometric on each facet and whose image is a [simple polygon](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md) together with its interior. The question asks whether every such $P$ has an edge unfolding along some set $E$ of its edges.

Distances are compared within one facet at a time, so along the surface and not through the solid. Since $f$ is injective, the facets do not overlap, and the boundary of the unfolded surface does not touch itself.

## Depends on

- [Convex polytope](../../part-01/platonic-solids-and-regular-polytopes/convex-polytope.md): the solid in three dimensions.
- [Full-dimensional convex polytope](../../part-01/platonic-solids-and-regular-polytopes/is-full-dim.md): the solid has dimension three.
- [Face of a convex polytope](../../part-01/platonic-solids-and-regular-polytopes/is-face.md): its edges are its one-dimensional faces, and its facets are its two-dimensional faces.
- [Simple polygons](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md): the boundary of the unfolded surface.

## Proof depends on

The question does not assume an answer.

## Sources

- [The Open Problems Project, problem 9](https://topp.openproblem.net/p9).
