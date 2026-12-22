# Metric cube complexes and Gromov's link condition

A finite-dimensional metric cube complex $X$ (built from Euclidean unit cubes $[0, 1]^k$ glued isometrically along faces) is locally $\mathrm{CAT}(0)$ if and only if the link of every vertex is a flag simplicial complex, and is globally $\mathrm{CAT}(0)$ if and only if in addition $X$ is simply connected.

A **cube complex** $X$ is a cell complex obtained from a disjoint union of Euclidean unit cubes $[0, 1]^k$ ($k \ge 0$) by gluing faces via Euclidean isometries, equipped with the induced length metric. For each vertex $v \in X^{(0)}$, the **link** $\operatorname{Lk}(v, X)$ is the piecewise spherical complex whose $(k-1)$-simplices correspond to corners of $k$-cubes incident to $v$, realized as all-right spherical simplices (all edge lengths $\pi/2$). A simplicial complex $L$ is **flag** if it has no double edges or loops (is simplicial) and every finite set of pairwise adjacent vertices spans a simplex of $L$.

**Theorem (Gromov's Link Condition — Bridson–Haefliger, Theorem II.5.20).** Let $X$ be a **finite-dimensional** cube complex equipped with the standard unit-cube metric.

1. $X$ is locally $\mathrm{CAT}(0)$ (has nonpositive curvature) if and only if for every vertex $v \in X^{(0)}$, the link $\operatorname{Lk}(v, X)$ is a **flag** simplicial complex.
2. $X$ is globally $\mathrm{CAT}(0)$ if and only if $X$ is simply connected and the link of every vertex is a flag simplicial complex.

**Proof outline.** By Bridson's finite-shapes completeness theorem (Bridson–Haefliger, Theorem I.7.19) and the link condition for piecewise Euclidean complexes with finitely many isometry types of shapes (Bridson–Haefliger, Theorem II.5.2 and Theorem II.5.4), a finite-dimensional metric cube complex is complete and is locally $\mathrm{CAT}(0)$ if and only if every vertex link $\operatorname{Lk}(v, X)$ is $\mathrm{CAT}(1)$. For an all-right spherical complex $L$, Gromov's lemma (Bridson–Haefliger, Theorem II.5.18) proves that $L$ is $\mathrm{CAT}(1)$ if and only if $L$ is flag: a missing simplex bounded by a $k$-clique produces a closed geodesic in $L$ of length strictly less than $2\pi$ (e.g., an empty triangle has perimeter $3 \cdot \tfrac{\pi}{2} = \tfrac{3\pi}{2} < 2\pi$, violating $\mathrm{CAT}(1)$), while flagness prevents any such short closed geodesic. Part (2) follows from (1) by the Cartan–Hadamard theorem (Bridson–Haefliger, Theorem II.4.1), since a finite-dimensional metric cube complex is complete.

## Depends on

- [CAT(0) space](../../../metric-geometry/nonpositive-curvature/cat-0-spaces/is-catzero.md)
- [Geodesic metric space](../../../../Geometry/metric-geometry/geodesics-in-metric-spaces/is-geodesic-space.md)
- [Metric convexity, uniqueness of geodesics, and CN inequality in CAT(0) spaces](../cat-0-geometry-and-flat-torus/cat-0-comparison-and-metric-convexity.md)

## Proof depends on

- [Metric convexity, uniqueness of geodesics, and CN inequality in CAT(0) spaces](../cat-0-geometry-and-flat-torus/cat-0-comparison-and-metric-convexity.md)
- [CAT(0) space](../../../metric-geometry/nonpositive-curvature/cat-0-spaces/is-catzero.md)

## Sources

- M. Gromov, *Hyperbolic groups*, in *Essays in Group Theory* (S. M. Gersten, ed.), MSRI Publications 8, Springer, 1987, 75–263, [DOI 10.1007/978-1-4613-9586-7_3](https://doi.org/10.1007/978-1-4613-9586-7_3), Section 4.2.C.
- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [DOI 10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Chapter II.4 (Theorem II.4.1) and Chapter II.5 (Theorems II.5.4, II.5.18, II.5.20).
