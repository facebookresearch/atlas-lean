# A single facet-direction crossing swaps silhouette chains

Let $P$ be a full-dimensional convex polytope in $\mathbb R^3$, let $f$ be a facet of $P$ and let $d$ be a direction in the plane of $f$ and in the plane of no other facet, except that of the opposite parallel facet $f'$ if $P$ has one. Let $\varepsilon$ be a small vector normal to the plane of $f$, so that $d+\varepsilon$ makes $f$ invisible and $d-\varepsilon$ makes $f$ visible, and no facet other than $f$ and its opposite parallel facet $f'$ (if $P$ has one) changes visibility. For an admissible direction $u$, write $S_u(f)$ for the set of edges $e$ of $f$ whose projection $\pi_{u/|u|}(e)$ is a side of the polygon $\pi_{u/|u|}(P)$.

Crossing the plane of $f$ swaps the silhouette chains of the facets that change visibility and leaves every other edge alone. For $f$ itself, $S_{d+\varepsilon}(f)=U_d(f)$ and $S_{d-\varepsilon}(f)=L_d(f)$, its upper chain $U_d(f)$ and lower chain $L_d(f)$. If the opposite parallel facet $f'$ exists, its chains switch in the reverse order: $S_{d+\varepsilon}(f')=L_d(f')$ and $S_{d-\varepsilon}(f')=U_d(f')$. Every edge of $P$ incident to neither $f$ nor $f'$ keeps its silhouette membership. This local swap is what [the compensating-pairs theorem](equiprojectivity-by-compensating-pairs-theorem.md) uses to count which edges enter and leave the silhouette at each crossing.

## Depends on

- [Equiprojective convex polyhedra with a given number of sides](../k-equiprojective-convex-polyhedra.md), for the projection and its admissible directions.
- [The upper and lower chains of a facet](upper-and-lower-chains-of-a-facet.md)
- [Silhouette edges in an admissible view of a convex polyhedron](../silhouette-edges-of-convex-polyhedra.md), which selects exactly the edges between facets of opposite visibility.

## Proof depends on

- [The silhouette edges of a facet across its direction plane](silhouette-edges-of-a-facet-across-its-direction-plane.md)
- [The silhouette edges of the opposite parallel facet](silhouette-edges-of-the-opposite-parallel-facet.md)

## Sources

- M. Hasan and A. Lubiw, [*Equiprojective polyhedra*](https://doi.org/10.1016/j.comgeo.2007.05.002), *Computational Geometry* 40 (2008), 148–155; also the authors' CCCG 2003 version, pp. 47–50, §3: p. 49, the paragraph introducing $d$ and $\varepsilon$, where the two perturbed directions "make $f$ invisible and visible, respectively, and affect no other faces except $f'$ if it exists"; Lemma 3.2, Corollary 3.1 and Figure 3.
