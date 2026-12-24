# Single-path unfoldings of convex polyhedra

Let $P\subset\mathbb R^3$ be a full-dimensional convex polytope. A *zipper cut* is a continuous injective path $\gamma:[0,1]\to\partial P$ that is affine on each interval of a finite partition of $[0,1]$ and visits every vertex of $P$. Between successive vertices the path may bend and cross facet interiors. It need not follow the edges of $P$.

To describe the cut, choose a finite triangulation of $\partial P$ that subdivides the facets and contains the path as a chain of edges. Form $D$ from separate copies of the triangles by gluing them point for point along every shared edge that is not an edge of the chain. Make no other identifications.

A *zipper unfolding* lays out the entire cut surface $D$ as one polygon in the plane. We require $D$ to be a closed topological disk and the layout $f:D\to\mathbb R^2$ to be continuous and isometric on each triangle. Here non-overlap allows boundary contact: if distinct points $x,y\in D$ satisfy $f(x)=f(y)$, both must lie on the boundary of $D$.

**Question as posed (TOPP 77).** Does every such $P$ admit a zipper cut and a zipper unfolding along it?

## Depends on

- [Convex polytope](../../part-01/platonic-solids-and-regular-polytopes/convex-polytope.md): the solid and its vertex set.
- [Full-dimensional convex polytope](../../part-01/platonic-solids-and-regular-polytopes/is-full-dim.md): the solid has dimension three.
- [Face of a convex polytope](../../part-01/platonic-solids-and-regular-polytopes/is-face.md): the facets are its two-dimensional faces.

## Proof depends on

The question does not assume an answer.

## Sources

- [The Open Problems Project, problem 77](https://topp.openproblem.net/p77).
