# Silhouette edges in an admissible view of a convex polyhedron

Let $P\subset\mathbb R^3$ be a full-dimensional convex polytope and let $u$ be an admissible unit direction, not parallel to any facet plane. Put a facet $f$ in the positive or negative class according to the sign of $u\cdot n_f$, where $n_f$ is its outward unit normal: it is perpendicular to the direction space of $f$ and satisfies $n_f\cdot(x-y)\le 0$ for every $x\in P$ and $y\in f$. An edge of $P$, meaning a nonempty exposed face of affine dimension one, projects in its entirety to a side of the boundary polygon of $\pi_u(P)$, meaning a nonempty one-dimensional exposed face of the projected polytope, if and only if its two distinct incident facets belong to opposite classes. A facet is incident to an edge when it contains that edge, and opposite classes mean that the two inner products against $u$ have a strictly negative product. In particular, projection gives a bijection between those edges and the sides of the projected polygon.

## Expansion

Statement prerequisites:

- [Equiprojective convex polyhedra with a given number of sides](k-equiprojective-convex-polyhedra.md), for the admissible direction and the projection.
- [Face of a convex polytope](../../part-01/platonic-solids-and-regular-polytopes/is-face.md), with the usual two incident facets at a three-dimensional polytope edge.

Proof prerequisites:

- [Face of a convex polytope](../../part-01/platonic-solids-and-regular-polytopes/is-face.md).

## Sources

- M. Hasan and A. Lubiw, [*Equiprojective polyhedra*](https://doi.org/10.1016/j.comgeo.2007.05.002), *Computational Geometry* 40 (2008), 148–155; also the authors' CCCG 2003 version, pp. 47–50, opening of §3 (bijection between shadow sides and edges incident to a visible and an invisible facet).
