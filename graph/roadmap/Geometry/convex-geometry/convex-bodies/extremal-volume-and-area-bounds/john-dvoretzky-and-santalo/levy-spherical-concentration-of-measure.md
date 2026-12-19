# Lévy's spherical isoperimetric and concentration of measure inequality

Among all Borel subsets of the unit sphere $S^{n-1}$ of given normalized surface measure, geodesic spherical caps minimize the measure of every $\varepsilon$-neighborhood, forcing every $L$-Lipschitz function on $S^{n-1}$ to concentrate with sub-Gaussian tails around its median.

Let $n \ge 3$ and let $(S^{n-1}, d, \sigma)$ be the Euclidean unit sphere in $\mathbb{R}^n$ equipped with the geodesic distance $d(x, y) = \arccos\langle x, y \rangle$ and the normalized rotation-invariant probability measure $\sigma$ ($\sigma(S^{n-1}) = 1$).

**Lévy's spherical isoperimetric inequality.** For every nonempty closed (or Borel) set $A \subseteq S^{n-1}$ and every $\varepsilon > 0$, let $C \subseteq S^{n-1}$ be a closed geodesic cap with $\sigma(C) = \sigma(A)$. Then the closed $\varepsilon$-neighborhood $A_\varepsilon = \{x \in S^{n-1} : d(x, A) \le \varepsilon\}$ satisfies $\sigma(A_\varepsilon) \ge \sigma(C_\varepsilon)$. In particular, if $\sigma(A) \ge 1/2$, then

$$\sigma(A_\varepsilon) \ge 1 - \sqrt{\frac{\pi}{8}}\, e^{-(n-2)\varepsilon^2/2}.$$

**Concentration of Lipschitz functions.** Let $f : (S^{n-1}, d) \to \mathbb{R}$ be $L$-Lipschitz ($L > 0$) with median $M_f$ (so $\sigma(\{f \le M_f\}) \ge 1/2$ and $\sigma(\{f \ge M_f\}) \ge 1/2$). Applying the isoperimetric bound to $\{f \le M_f\}$ and $\{f \ge M_f\}$ yields, for every $t > 0$,

$$\sigma\!\left(\{x \in S^{n-1} : |f(x) - M_f| > t\}\right) \le \sqrt{\frac{\pi}{2}}\, \exp\!\left(-\frac{(n - 2) t^2}{2 L^2}\right).$$

## Depends on

- [Round Sphere Metric](../../../../differential-geometry/differentiable-manifolds/riemannian-geometry/conformal-classes-of-riemannian-metrics/round-sphere-metric.md)

## Proof depends on

- [Round Sphere Metric](../../../../differential-geometry/differentiable-manifolds/riemannian-geometry/conformal-classes-of-riemannian-metrics/round-sphere-metric.md)
- [Blaschke selection theorem](../../brunn-minkowski-and-pr-kopa-leindler-inequalitie/mixed-volumes-and-aleksandrov-fenchel/blaschke-selection-theorem.md)

## Sources

- M. Ledoux, [*The Concentration of Measure Phenomenon*](https://doi.org/10.1090/surv/089), AMS Mathematical Surveys and Monographs 89, 2001, Ch. 2, Theorem 2.1 and Corollary 2.4, pp. 23–28.
- S. Artstein-Avidan, A. Giannopoulos, and V. D. Milman, [*Asymptotic Geometric Analysis, Part I*](https://doi.org/10.1090/surv/202), AMS, 2015, Ch. 3, §3.1, Theorem 3.1.1 and Corollary 3.1.5.
