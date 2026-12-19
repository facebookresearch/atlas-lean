# Steiner symmetrization of convex bodies

Given a compact convex set $K \subset \mathbb{R}^n$ and a unit direction $u \in S^{n-1}$, Steiner symmetrization $S_u(K)$ replaces each nonempty chord of $K$ parallel to $u$ by a chord of equal length centered on the hyperplane $u^\perp$, preserving convexity, compactness, and volume while driving $K$ toward a Euclidean ball.

Let $n \ge 1$, let $K \in \mathcal{K}^n$ be a nonempty compact convex set in $\mathbb{R}^n$, and fix a unit vector $u \in S^{n-1}$ with orthogonal hyperplane $H = u^\perp$. Let $P_H(K)$ be the orthogonal projection of $K$ onto $H$. For each $y \in P_H(K)$, the slice $\{t \in \mathbb{R} : y + t u \in K\}$ is a nonempty compact interval $[f_-(y), f_+(y)]$ with length $L(y) = f_+(y) - f_-(y) \ge 0$.

The **Steiner symmetral** of $K$ with respect to $H = u^\perp$ is

$$S_u(K) = \left\{y + t u : y \in P_H(K),\; |t| \le \frac{1}{2} L(y)\right\}.$$

Then:

1. $S_u(K)$ is a nonempty compact convex set symmetric with respect to reflection across $H$.
2. By Fubini's theorem, $\operatorname{vol}_n(S_u(K)) = \operatorname{vol}_n(K)$.
3. $S_u$ preserves origin-symmetry, does not increase diameter or surface area, and if $K$ is origin-symmetric then $\operatorname{vol}_n(S_u(K)^\circ) \ge \operatorname{vol}_n(K^\circ)$.
4. When $K$ has nonempty interior, there exists a sequence of unit directions $u_1, u_2, \dots \in S^{n-1}$ such that the iterated Steiner symmetrals converge in the Hausdorff metric to the Euclidean ball of volume $\operatorname{vol}_n(K)$ centered at the origin.

## Depends on

- [Convex set](../../../convex-set.md)
- [Blaschke selection theorem](../../brunn-minkowski-and-pr-kopa-leindler-inequalitie/mixed-volumes-and-aleksandrov-fenchel/blaschke-selection-theorem.md)
- [Polar of a set](../../../../../Analysis/convex-analysis-and-variations/convex-cones-polars-and-convex-topology/polar-sets/polar-set.md)

## Proof depends on

- [Convex set](../../../convex-set.md)
- [Blaschke selection theorem](../../brunn-minkowski-and-pr-kopa-leindler-inequalitie/mixed-volumes-and-aleksandrov-fenchel/blaschke-selection-theorem.md)
- [Brunn–Minkowski inequality](../../brunn-minkowski-and-pr-kopa-leindler-inequalitie/brunn-minkowski.md)

## Sources

- R. Schneider, [*Convex Bodies: The Brunn–Minkowski Theory*](https://doi.org/10.1017/CBO9781139003858), 2nd ed., Cambridge University Press, 2014, Ch. 10, §10.3, pp. 536–540.
- S. Artstein-Avidan, A. Giannopoulos, and V. D. Milman, [*Asymptotic Geometric Analysis, Part I*](https://doi.org/10.1090/surv/202), AMS, 2015, Ch. 1, §1.3, Proposition 1.3.4.
