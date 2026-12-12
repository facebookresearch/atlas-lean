# The silhouette edges of a facet across its direction plane

Let $P$ be a full-dimensional convex polytope in $\mathbb R^3$, let $f$ be a facet of $P$ and let $d$ be a direction in the plane of $f$ and in the plane of no other facet, except that of the opposite parallel facet $f'$ if $P$ has one. Let $\varepsilon$ be a small vector normal to the plane of $f$, so that $d+\varepsilon$ makes $f$ invisible and $d-\varepsilon$ makes $f$ visible, and no other facet changes visibility. Write $S_d(f)$ for the edges of $f$ that are edges of the shadow of $P$ in direction $d$.

Then $S_{d+\varepsilon}(f)=U_d(f)$ and $S_{d-\varepsilon}(f)=L_d(f)$: on the side where $f$ is invisible its silhouette edges are its upper chain, and on the side where it is visible they are its lower chain.

## Depends on

- [The upper and lower chains of a facet](upper-and-lower-chains-of-a-facet.md)
- [Silhouette edges in an admissible view of a convex polyhedron](../silhouette-edges-of-convex-polyhedra.md), which selects exactly the edges between facets of opposite visibility.

## Proof depends on

- At an edge of $f$, the outward normal of the other incident facet, projected into the plane of $f$, points outward perpendicular to that edge.
- The source's proof is Figure 3(b, c).

## Sources

- M. Hasan and A. Lubiw, [*Equiprojective polyhedra*](https://doi.org/10.1016/j.comgeo.2007.05.002), *Computational Geometry* 40 (2008), 148–155; read in the authors' version in the CCCG 2003 proceedings, paginated 1 to 4 within the paper in the copy read, whose numbering these locators follow and whose published numbering and text were not checked: §3, Lemma 3.2 with Figure 3(b, c).
