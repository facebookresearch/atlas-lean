# Hypothesis-removal checks for Bonnet–Myers and Hopf–Rinow

Both main hypotheses of the Bonnet–Myers theorem are necessary: weakening $K \ge K_{\min} > 0$ to $K \ge 0$ permits complete manifolds of infinite diameter ($\mathbb{R}^2$ and the flat cylinder $S^1 \times \mathbb{R}$), while dropping geodesic completeness permits noncompact manifolds with $K \equiv 1$ everywhere (the punctured unit sphere $S^2(1) \setminus \{p\}$).

Consider the two hypothesis removals in dimension $n = 2$ (where $\operatorname{Ric} = K g$):

1. (**Weakening $K \ge K_{\min} > 0$ to $K \ge 0$.**) Both the Euclidean plane $(\mathbb{R}^2, dx^2 + dy^2)$ and the flat circular cylinder $(S^1(1) \times \mathbb{R}, d\theta^2 + dz^2)$ are connected, geodesically complete smooth Riemannian $2$-manifolds without boundary satisfying $K \equiv 0 \ge 0$ (hence $\operatorname{Ric} \equiv 0$). Both are noncompact with $\operatorname{diam} = +\infty$, and $S^1(1) \times \mathbb{R}$ additionally has infinite fundamental group $\pi_1(S^1 \times \mathbb{R}) \cong \mathbb{Z}$.
2. (**Dropping geodesic completeness while keeping $K \equiv 1$.**) Fix a point $p \in S^2(1)$ and let $M = S^2(1) \setminus \{p\}$ with the restriction of the round unit metric. Then $M$ is a connected smooth Riemannian $2$-manifold without boundary satisfying $K \equiv 1 > 0$ and $\operatorname{Ric} \equiv g$ everywhere. However, $M$ is neither compact nor geodesically complete: a unit-speed meridian approaching $p$ has finite length $\pi/2$ from the equator and cannot be extended in $M$, so the compactness conclusion fails consistently with the Hopf–Rinow theorem. Note that $\operatorname{diam}(M) = \pi$ still holds (attained by every antipodal pair other than $\{p, -p\}$), so this example isolates the necessity of completeness for compactness.

## Depends on

- [Bonnet–Myers theorem](bonnet-myers-theorem.md)
- [Hopf–Rinow theorem](../../hopf-rinow-theorem/hopf-rinow.md)
- [Worked capstone: round 2-sphere curvature, Gauss–Bonnet, and Bonnet–Myers sharpness](round-two-sphere-curvature-diameter-capstone.md)

## Proof depends on

- [Bonnet–Myers theorem](bonnet-myers-theorem.md)
- [Hopf–Rinow theorem](../../hopf-rinow-theorem/hopf-rinow.md)
- [Worked capstone: round 2-sphere curvature, Gauss–Bonnet, and Bonnet–Myers sharpness](round-two-sphere-curvature-diameter-capstone.md)
- [Euclidean space has zero sectional curvature](../../curvature-of-riemannian-manifolds/sectional-curvature-vector-space.md)

## Sources

- J. M. Lee, [*Introduction to Riemannian Manifolds*](https://doi.org/10.1007/978-3-319-91755-9), 2nd ed., Springer GTM 176, 2018, Ch. 6 (Examples 6.21–6.22) and Ch. 11 (Remark after Theorem 11.8).
- M. P. do Carmo, [*Riemannian Geometry*](https://doi.org/10.1007/978-1-4757-2201-7), Birkhäuser, 1992, Ch. 7, §2 and Ch. 9, §3.
