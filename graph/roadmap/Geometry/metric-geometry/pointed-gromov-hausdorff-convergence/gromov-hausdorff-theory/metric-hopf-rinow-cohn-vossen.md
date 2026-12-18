# Metric Hopf–Rinow (Cohn–Vossen) theorem

Every complete, locally compact length metric space is proper (every closed bounded subset is compact) and is a geodesic metric space (every pair of points is joined by a shortest path realizing their distance).

Let $(X, d)$ be a complete, locally compact metric space that is a **length space** (for all $x, y \in X$, $d(x, y)$ equals the infimum of the lengths of all continuous paths connecting $x$ and $y$, and $d(x, y) < \infty$). Then:

1. (**Properness.**) Every closed bounded subset of $(X, d)$ is compact.
2. (**Existence of minimizing geodesics.**) For every $x, y \in X$, there exists a constant-speed minimizing geodesic segment $\gamma : [0, d(x, y)] \to X$ with $\gamma(0) = x$, $\gamma(d(x, y)) = y$, and $d(\gamma(s), \gamma(t)) = |s - t|$ for all $s, t \in [0, d(x, y)]$.

Local compactness cannot be dropped: joining two points by infinitely many arcs of lengths $1 + 1/n$ ($n \ge 1$) produces a complete, bounded, non-locally-compact length space in which the two endpoints have distance $1$ yet are joined by no minimizing geodesic.

## Depends on

- [Length space](../../geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/is-length-space.md)
- [Geodesic metric space](../../geodesics-in-metric-spaces/is-geodesic-space.md)

## Proof depends on

- [Length space](../../geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/is-length-space.md)
- [Geodesic metric space](../../geodesics-in-metric-spaces/is-geodesic-space.md)

## Sources

- D. Burago, Yu. Burago, and S. Ivanov, [*A Course in Metric Geometry*](https://doi.org/10.1090/gsm/033), AMS GSM 33, 2001, Ch. 2, §2.5.2, Theorem 2.5.28, pp. 52–54.
- M. R. Bridson and A. Haefliger, [*Metric Spaces of Non-Positive Curvature*](https://doi.org/10.1007/978-3-662-12494-9), Springer Grundlehren 319, 1999, Ch. I.3, Proposition 3.7.
