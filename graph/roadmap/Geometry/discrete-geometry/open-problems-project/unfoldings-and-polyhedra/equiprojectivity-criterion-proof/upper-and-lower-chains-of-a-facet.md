# The upper and lower chains of a facet

Let $P$ be a full-dimensional convex polytope in $\mathbb R^3$, let $f$ be a facet of $P$ with outward unit normal $n_f$, and let $d$ be a direction in the plane of $f$ and in the plane of no other facet, except that of the opposite parallel facet $f'$ if $P$ has one.

A facet $g$ is **visible** from a view direction $u$ when $u\cdot n_g>0$, with $n_g$ the outward unit normal of $g$ — that is, when $g$ is in the positive class of [Silhouette edges in an admissible view of a convex polyhedron](../silhouette-edges-of-convex-polyhedra.md). An edge $e$ of $f$ is **visible in the plane of $f$ from $d$** when $d\cdot m_e>0$, where $m_e$ is the outward unit normal of $e$ within the plane of $f$. Since $d$ lies in the plane of no facet other than $f$ and $f'$, no edge of $f$ is parallel to $d$, so $d\cdot m_e\ne0$ for every edge.

The edges of $f$ therefore split into two chains with respect to $d$: the **upper chain** $U_d(f)$ of the edges visible in the plane of $f$ from $d$, and the **lower chain** $L_d(f)$ of the rest.

## Depends on

- [Silhouette edges in an admissible view of a convex polyhedron](../silhouette-edges-of-convex-polyhedra.md).

## Sources

- M. Hasan and A. Lubiw, [*Equiprojective polyhedra*](https://doi.org/10.1016/j.comgeo.2007.05.002), *Computational Geometry* 40 (2008), 148–155; also the authors' CCCG 2003 version, pp. 47–50, §3, the paragraph defining $L_d(f)$ and $U_d(f)$ with Figure 3(a).
