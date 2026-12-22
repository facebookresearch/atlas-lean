# Gromov–Hausdorff limit of compact length spaces is a length space

If a sequence of compact length metric spaces converges in the Gromov–Hausdorff distance to a compact metric space $X$, then $X$ is itself a compact length space, and hence a geodesic metric space.

Let $(X_n, d_n)$ ($n \ge 1$) be nonempty compact length metric spaces converging in the Gromov–Hausdorff distance $d_{\mathrm{GH}}(X_n, X) \to 0$ to a nonempty compact metric space $(X, d)$. Then:

1. For every $x, y \in X$ and every $\varepsilon > 0$, $X$ contains an $\varepsilon$-midpoint $z \in X$ satisfying $|d(x, z) - \frac{1}{2}d(x, y)| \le \varepsilon$ and $|d(z, y) - \frac{1}{2}d(x, y)| \le \varepsilon$; by compactness, $X$ contains an exact midpoint $m$ with $d(x, m) = d(m, y) = \frac{1}{2}d(x, y)$.
2. Consequently, $(X, d)$ is a compact length space, and by the metric Hopf–Rinow theorem $(X, d)$ is a geodesic metric space.

More generally, any complete Gromov–Hausdorff limit of length spaces is a length space (Burago–Burago–Ivanov, Theorem 7.5.1); local compactness is what upgrades the length-space conclusion to existence of minimizing geodesics.

## Depends on

- [Length space](../../geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/is-length-space.md)
- [Geodesic metric space](../../geodesics-in-metric-spaces/is-geodesic-space.md)
- [Metric Hopf–Rinow (Cohn–Vossen) theorem](metric-hopf-rinow-cohn-vossen.md)

## Proof depends on

- [Length space](../../geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/is-length-space.md)
- [Metric Hopf–Rinow (Cohn–Vossen) theorem](metric-hopf-rinow-cohn-vossen.md)

## Sources

- D. Burago, Yu. Burago, and S. Ivanov, [*A Course in Metric Geometry*](https://doi.org/10.1090/gsm/033), AMS GSM 33, 2001, Ch. 7, §7.5, Theorem 7.5.1, pp. 262–264.
