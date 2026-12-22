# Existence and uniqueness of the Santaló point

Every compact convex body $K \subset \mathbb{R}^n$ with nonempty interior possesses a unique interior point $s(K) \in \operatorname{int}(K)$, the Santaló point, minimizing the volume of the translated polar body $(K - z)^\circ$, and $z = s(K)$ is uniquely characterized by the polar body having barycenter at the origin.

Let $n \ge 1$ and let $K \subset \mathbb{R}^n$ be a compact convex body with nonempty interior. For each $z \in \operatorname{int}(K)$, let $(K - z)^\circ$ be the polar body of $K - z$ (all $y \in \mathbb{R}^n$ with $\langle x - z, y \rangle \le 1$ on $K$), and consider the function

$$\Phi_K(z) = \operatorname{vol}_n\!\left((K - z)^\circ\right) \qquad (z \in \operatorname{int}(K)).$$

Then:

1. $\Phi_K$ is smooth, strictly convex on $\operatorname{int}(K)$, and satisfies $\Phi_K(z) \to +\infty$ as $z \to \partial K$.
2. Hence $\Phi_K$ attains a unique minimum at a point $s(K) \in \operatorname{int}(K)$ (the **Santaló point** of $K$).
3. An interior point $z \in \operatorname{int}(K)$ equals $s(K)$ if and only if the centroid (barycenter) of $(K - z)^\circ$ is the origin: $\int_{(K - z)^\circ} y\,dy = 0$. In particular, when $K = -K$, $s(K) = 0$.

## Depends on

- [Convex set](../../../convex-set.md)
- [Polar of a set](../../../../../Analysis/convex-analysis-and-variations/convex-cones-polars-and-convex-topology/polar-sets/polar-set.md)

## Proof depends on

- [Convex set](../../../convex-set.md)
- [Polar of a set](../../../../../Analysis/convex-analysis-and-variations/convex-cones-polars-and-convex-topology/polar-sets/polar-set.md)

## Sources

- R. Schneider, [*Convex Bodies: The Brunn–Minkowski Theory*](https://doi.org/10.1017/CBO9781139003858), 2nd ed., Cambridge University Press, 2014, Ch. 10, §10.5, Theorem 10.5.7, pp. 545–547.
- M. Meyer and A. Pajor, [*On the Blaschke–Santaló inequality*](https://doi.org/10.1007/BF01199119), Arch. Math. 55 (1990), 82–93, Lemma 1.
