# The upper and lower chains of a facet

Let $P$ be a full-dimensional convex polytope in $\mathbb R^3$, let $f$ be a facet of $P$ and let $d$ be a direction in the plane of $f$ and in the plane of no other facet, except that of the opposite parallel facet $f'$ if $P$ has one. Let $\varepsilon$ be a small vector normal to the plane of $f$, so that $d+\varepsilon$ makes $f$ invisible and $d-\varepsilon$ makes $f$ visible, and no other facet changes visibility. Write $S_d(f)$ for the edges of $f$ that are edges of the shadow of $P$ in direction $d$.

The edges of $f$ split into two chains with respect to $d$: the **upper chain** $U_d(f)$, the edges of $f$ visible in the plane of $f$ from direction $d$, and the **lower chain** $L_d(f)$, the remaining edges. The two chains share their endpoints, the two vertices of $f$ extreme in the direction $d$ within the plane of $f$, and together they are all the edges of $f$.

## Depends on

- [Equiprojective convex polyhedra with a given number of sides](../k-equiprojective-convex-polyhedra.md), for the projection and its admissible directions.
- [Silhouette edges in an admissible view of a convex polyhedron](../silhouette-edges-of-convex-polyhedra.md).

## Sources

- M. Hasan and A. Lubiw, [*Equiprojective polyhedra*](https://doi.org/10.1016/j.comgeo.2007.05.002), *Computational Geometry* 40 (2008), 148–155; read in the authors' CCCG 2003 version, whose numbering these locators follow: §3, the paragraph defining $L_d(f)$ and $U_d(f)$ with Figure 3(a).
