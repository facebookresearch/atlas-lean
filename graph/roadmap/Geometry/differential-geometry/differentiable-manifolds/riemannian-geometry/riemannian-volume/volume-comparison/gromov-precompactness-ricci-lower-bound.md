# Gromov precompactness for manifolds with Ricci lower bound

For fixed dimension $n \ge 2$, Ricci lower bound $\kappa \in \mathbb{R}$, and diameter upper bound $D > 0$, the class of closed Riemannian $n$-manifolds with $\operatorname{Ric} \ge (n - 1)\kappa g$ and $\operatorname{diam} \le D$ is precompact in the Gromov–Hausdorff topology.

Fix an integer $n \ge 2$, a real number $\kappa \in \mathbb{R}$, and a positive real $D > 0$. Let $\mathcal{M}(n, \kappa, D)$ be the class of isometry classes of compact, connected smooth $n$-dimensional Riemannian manifolds $(M, g)$ without boundary satisfying

$$\operatorname{Ric}_g \ge (n - 1)\kappa g, \qquad \operatorname{diam}(M, d_g) \le D.$$

Then:

1. Let $D_0 = \min\{D, \pi/\sqrt{\kappa}\}$ when $\kappa > 0$ and $D_0 = D$ when $\kappa \le 0$. For every $\varepsilon$ with $0 < \varepsilon \le 2D_0$, every $(M, g) \in \mathcal{M}(n, \kappa, D)$ admits an $\varepsilon$-net of cardinality at most $V_\kappa^n(D_0) / V_\kappa^n(\varepsilon/2)$, obtained by applying Bishop–Gromov relative volume comparison to a maximal $\varepsilon$-separated set.
2. Consequently, $\mathcal{M}(n, \kappa, D)$ is precompact in the Gromov–Hausdorff metric on compact metric spaces: every sequence in $\mathcal{M}(n, \kappa, D)$ has a subsequence converging in the Gromov–Hausdorff distance to a compact length space.
3. Dropping the diameter bound yields pointed Gromov–Hausdorff precompactness for complete pointed manifolds $(M, g, p)$ with $\operatorname{Ric}_g \ge (n - 1)\kappa g$.

## Depends on

- [Bishop–Gromov relative volume comparison theorem](bishop-gromov-volume-comparison.md)
- [Pointed Gromov–Hausdorff convergence](../../../../../metric-geometry/pointed-gromov-hausdorff-convergence/pointed-ghconverges.md)

## Proof depends on

- [Bishop–Gromov relative volume comparison theorem](bishop-gromov-volume-comparison.md)
- [Pointed Gromov–Hausdorff convergence](../../../../../metric-geometry/pointed-gromov-hausdorff-convergence/pointed-ghconverges.md)

## Sources

- M. Gromov, [*Metric Structures for Riemannian and Non-Riemannian Spaces*](https://doi.org/10.1007/978-0-8176-4583-0), Birkhäuser, 1999, Ch. 5, §5.3, Theorem 5.3, pp. 274–276.
- P. Petersen, [*Riemannian Geometry*](https://doi.org/10.1007/978-3-319-26654-1), 3rd ed., Springer GTM 171, 2016, Ch. 11, §11.1, Corollary 11.1.12.
