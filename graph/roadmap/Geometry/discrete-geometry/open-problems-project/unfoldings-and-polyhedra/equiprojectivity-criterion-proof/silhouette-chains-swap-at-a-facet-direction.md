# A single facet-direction crossing swaps silhouette chains

Let $P$ be a full-dimensional convex polytope in $\mathbb R^3$, let $f$ be a facet of $P$ and let $d$ be a direction in the plane of $f$ and in the plane of no other facet, except that of the opposite parallel facet $f'$ if $P$ has one. Let $\varepsilon$ be a small vector normal to the plane of $f$, so that $d+\varepsilon$ makes $f$ invisible and $d-\varepsilon$ makes $f$ visible, and no other facet changes visibility. Write $S_d(f)$ for the edges of $f$ that are edges of the shadow of $P$ in direction $d$.

Crossing the plane of $f$ swaps the silhouette chains of the facets that change visibility and leaves every other edge alone: $S_{d+\varepsilon}(f)=U_d(f)$ and $S_{d-\varepsilon}(f)=L_d(f)$; if the opposite parallel facet $f'$ exists, $S_{d+\varepsilon}(f')=L_d(f')$ and $S_{d-\varepsilon}(f')=U_d(f')$, the reverse order; and every edge of $P$ incident to neither $f$ nor $f'$ keeps its silhouette membership, because no other facet changes visibility; that last clause is derived here from the source's observation that the perturbation affects no facet other than $f$ and $f'$.

## Depends on

- [Equiprojective convex polyhedra with a given number of sides](../k-equiprojective-convex-polyhedra.md), for the projection and its admissible directions.
- [The upper and lower chains of a facet](upper-and-lower-chains-of-a-facet.md)

## Proof depends on

- [The silhouette edges of a facet across its direction plane](silhouette-edges-of-a-facet-across-its-direction-plane.md)
- [The silhouette edges of the opposite parallel facet](silhouette-edges-of-the-opposite-parallel-facet.md)
- [Silhouette edges in an admissible view of a convex polyhedron](../silhouette-edges-of-convex-polyhedra.md), which selects exactly the edges between facets of opposite visibility.

## Sources

- M. Hasan and A. Lubiw, [*Equiprojective polyhedra*](https://doi.org/10.1016/j.comgeo.2007.05.002), *Computational Geometry* 40 (2008), 148–155; read in the authors' version in the CCCG 2003 proceedings, paginated 1 to 4 within the paper in the copy read, whose numbering these locators follow and whose published numbering and text were not checked: §3, Lemma 3.2, Corollary 3.1 and Figure 3.
