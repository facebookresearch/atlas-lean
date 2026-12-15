# The silhouette edges of a facet across its direction plane

Let $P$ be a full-dimensional convex polytope in $\mathbb R^3$, let $f$ be a facet of $P$ and let $d$ be a direction in the plane of $f$ and in the plane of no other facet, except that of the opposite parallel facet $f'$ if $P$ has one. Let $\varepsilon$ be a small vector normal to the plane of $f$, so that $d+\varepsilon$ makes $f$ invisible and $d-\varepsilon$ makes $f$ visible, and no facet other than $f$ and its opposite parallel facet $f'$ (if $P$ has one) changes visibility. For an admissible direction $u$, write $S_u(f)$ for the set of edges $e$ of $f$ whose projection $\pi_{u/|u|}(e)$ is a side of the polygon $\pi_{u/|u|}(P)$.

Then $S_{d+\varepsilon}(f)=U_d(f)$ and $S_{d-\varepsilon}(f)=L_d(f)$: on the side where $f$ is invisible its silhouette edges are its upper chain, and on the side where it is visible they are its lower chain.

## Depends on

- [Equiprojective convex polyhedra with a given number of sides](../k-equiprojective-convex-polyhedra.md), for the projection and its admissible directions.
- [The upper and lower chains of a facet](upper-and-lower-chains-of-a-facet.md)
- [Silhouette edges in an admissible view of a convex polyhedron](../silhouette-edges-of-convex-polyhedra.md), which selects exactly the edges between facets of opposite visibility.

## Proof depends on

- At an edge of $f$, the outward normal of the other incident facet, projected into the plane of $f$, points outward perpendicular to that edge.

## Sources

- M. Hasan and A. Lubiw, [*Equiprojective polyhedra*](https://doi.org/10.1016/j.comgeo.2007.05.002), *Computational Geometry* 40 (2008), 148–155; also the authors' CCCG 2003 version, pp. 47–50, §3, Lemma 3.2 with Figure 3(b, c).
