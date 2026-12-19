# Local index is independent of the parametrization

**Lemma (Paulin, §6.7, Exercise E.80(2–3), p. 246).** Let $M\subset\mathbb R^3$ be a smooth embedded surface and let $Y$ be a smooth tangent vector field with an isolated zero at $p\in M$. Choose a smooth local parametrization $\phi$ from an open set $U\subset\mathbb R^2$ onto an open neighborhood of $p$ in $M$. Put $x_0=\phi^{-1}(p)$ and, for each $x\in U$, set $F_\phi(x)=(d\phi_x)^{-1}Y(\phi(x))$, using the inverse of the differential from $\mathbb R^2$ to $T_{\phi(x)}M$.

Write $S^1$ for the Euclidean unit circle. Choose $r_0>0$ so that for every $0<r\le r_0$ and every $v\in S^1$, the point $x_0+rv$ lies in $U$ and $F_\phi(x_0+rv)\ne 0$. For each such $r$, consider the map

$$
S^1\longrightarrow S^1,\qquad v\longmapsto\frac{F_\phi(x_0+rv)}{\|F_\phi(x_0+rv)\|},
$$

where $\|\cdot\|$ is the Euclidean norm. Within a parametrization, the degree of this map is independent of the sufficiently small radius $r$. The resulting integer, called the local index of $Y$ at $p$, is independent of the parametrization, even if the change of coordinates reverses orientation.

## Depends on

- [Smooth regular surface chart](../../smooth-embedded-surface-patches/is-surface-chart.md)

The construction uses the degree of a map from the unit circle to itself.

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=246), M1 Orsay, 2025–26, §6.7, Exercise E.80(2–3), p. 246: independence of the small radius in (2) and independence of the parametrization in (3).
