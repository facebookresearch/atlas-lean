# The link condition for piecewise Euclidean complexes

Let $X$ be a connected [piecewise Euclidean complex](finitely-many-shapes-give-a-complete-geodesic-space.md) with its metric $d$, and let $v$ be a vertex of $X$. The *link* $\operatorname{Lk}(v,X)$ is the set of the unit vectors at $v$ that point into a closed cell which contains $v$. Every such cell $C$ gives the spherical polytope of the unit vectors at $v$ that point into $C$, with the angle as distance, and these polytopes are glued along the ones of the common faces. The distance in $\operatorname{Lk}(v,X)$ is the infimum of the lengths of the paths that consist of finitely many great circle arcs, each in one of these polytopes, and $\infty$ if there is no such path.

**Theorem.** Suppose that the cells of $X$ have only finitely many isometry types. Then the following are equivalent.

- $X$ is locally $\mathrm{CAT}(0)$: for every $x\in X$ there is an $r>0$ such that the open ball of radius $r$ around $x$, with the restriction of $d$, is a [$\mathrm{CAT}(0)$ space](../../../metric-geometry/nonpositive-curvature/cat-0-spaces/is-catzero.md).
- The link of every vertex of $X$ is a [$\mathrm{CAT}(1)$ space](moussong-lemma-on-piecewise-spherical-complexes.md).

## Depends on

- [A piecewise Euclidean complex with finitely many shapes is a complete geodesic space](finitely-many-shapes-give-a-complete-geodesic-space.md), for piecewise Euclidean complexes and their metric
- [CAT(0) space](../../../metric-geometry/nonpositive-curvature/cat-0-spaces/is-catzero.md)
- [Moussong's lemma on piecewise spherical complexes with long edges](moussong-lemma-on-piecewise-spherical-complexes.md), for the definition of a $\mathrm{CAT}(1)$ space

## Proof depends on

- [A piecewise Euclidean complex with finitely many shapes is a complete geodesic space](finitely-many-shapes-give-a-complete-geodesic-space.md)

## Expansion

A good expansion proves that a small ball around a vertex is isometric to a ball in the Euclidean cone over its link, that a Euclidean cone is $\mathrm{CAT}(0)$ if and only if its base is $\mathrm{CAT}(1)$, and that the links of the other points are $\mathrm{CAT}(1)$ if the links of the vertices are.

## Related topics

- [Metric cube complexes and Gromov's link condition](../cube-complexes/metric-cube-complex-and-gromov-link-condition.md), the case of cubes

## Sources

- Michael W. Davis, *The Geometry and Topology of Coxeter Groups*, London Mathematical Society Monographs 32, Princeton University Press, 2008, [DOI 10.1515/9781400845941](https://doi.org/10.1515/9781400845941), Theorem I.3.5 (not read; unverified).
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [doi:10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Theorems II.5.2 and II.5.4 (not read; unverified).
