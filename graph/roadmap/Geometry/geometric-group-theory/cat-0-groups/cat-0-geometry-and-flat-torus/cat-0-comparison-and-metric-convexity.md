# Metric convexity, uniqueness of geodesics, and CN inequality in CAT(0) spaces

In a $\mathrm{CAT}(0)$ metric space $(X, d)$, every pair of points is joined by a unique geodesic segment varying continuously with its endpoints, the distance function between any two constant-speed geodesics is convex, the Bruhat–Tits $\mathrm{CN}$ inequality holds, and $X$ is contractible.

**Theorem (Bridson–Haefliger, Ch. II.1–II.2).** Let $(X, d)$ be a $\mathrm{CAT}(0)$ metric space.

1. (**Unique geodesics and contractibility.**) For every $x, y \in X$, there exists a unique geodesic segment $[x, y]$ from $x$ to $y$, depending continuously on $(x, y)$; fixing $x_0 \in X$ and contracting each $[x_0, x]$ at constant speed shows $X$ is contractible (Proposition II.1.4(1) and Corollary II.1.5).

2. (**Metric convexity.**) For any two constant-speed geodesics $c_1, c_2 : [0, 1] \to X$ and every $t \in [0, 1]$,

    $$
    d\bigl(c_1(t), c_2(t)\bigr) \le (1 - t)\, d\bigl(c_1(0), c_2(0)\bigr) + t\, d\bigl(c_1(1), c_2(1)\bigr).
    $$

3. (**Bruhat–Tits $\mathrm{CN}$ inequality.**) For every $p, q_1, q_2 \in X$, if $m$ is the midpoint of the unique geodesic segment $[q_1, q_2]$, then

    $$
    d(p, m)^2 \le \frac{1}{2}\, d(p, q_1)^2 + \frac{1}{2}\, d(p, q_2)^2 - \frac{1}{4}\, d(q_1, q_2)^2.
    $$

**Proof outline.** For (1), comparing a geodesic bigon between $x$ and $y$ to a degenerate Euclidean triangle forces the two geodesics to coincide. For (2), subdivide the quadrilateral with vertices $c_1(0), c_1(1), c_2(1), c_2(0)$ along the diagonal $[c_1(0), c_2(1)]$, apply the $\mathrm{CAT}(0)$ inequality to both comparison triangles in $\mathbb{E}^2$, and use the triangle inequality. For (3), compare $\Delta(p, q_1, q_2)$ with its Euclidean comparison triangle $\overline{\Delta}(\bar{p}, \bar{q}_1, \bar{q}_2)$ and apply the Euclidean parallelogram law at the midpoint $\bar{m}$ of $[\bar{q}_1, \bar{q}_2]$ (Bridson–Haefliger, Lemma II.1.9).

## Depends on

- [CAT(0) space](../../../metric-geometry/nonpositive-curvature/cat-0-spaces/is-catzero.md)
- [Geodesic segment](../../../../Geometry/metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md)

## Proof depends on

- [CAT(0) space](../../../metric-geometry/nonpositive-curvature/cat-0-spaces/is-catzero.md)
- [Geodesic segment](../../../../Geometry/metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md)

## Sources

- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [DOI 10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Chapter II.1 (Proposition II.1.4, Corollary II.1.5, Lemma II.1.9) and Chapter II.2 (Proposition II.2.2).
