# Shrinking-sphere integral at a zero of a tangent field

Let $(M,g)$ be a compact oriented smooth Riemannian manifold without boundary of dimension $n=2m\ge 2$. Let $V$ be a smooth tangent field with finite zero set $Z$, and fix $p\in Z$. Write $s:M\setminus Z\to SM$ for the section $s(x)=V(x)/\lVert V(x)\rVert_g$ of the unit tangent bundle. Use Chern’s angular form $\Pi$ with integral $+1$ on each oriented fibre.

In the connected component of $p$, let $B_r(p)$ be the open metric ball of radius $r>0$ small enough that its closure lies in a normal neighbourhood of $p$ and contains no other zero. Give $S_r(p)=\partial B_r(p)$ the boundary orientation of the ball, with the outward normal first. This is the opposite of the orientation on the same sphere as an inner boundary of $M\setminus B_r(p)$. Then

$$
\lim_{r\downarrow 0}\int_{S_r(p)}\bigl(s|_{S_r(p)}\bigr)^*\Pi
=\operatorname{ind}_p(V),
$$

where $\operatorname{ind}_p(V)$ is the degree of the direction of $V$ in a positively oriented orthonormal trivialization about $p$.

## Depends on

- [Smooth sections](../../smooth-sections-and-local-frames/smooth-section-of-a-vector-bundle/cn-section-of-a-fibre-bundle.md)
- [Unit tangent bundle](../../../riemannian-geometry/geodesic-flow/unit-tangent-bundle.md)
- [Chern’s angular form](chern-angular-form.md)
- [Local index from the direction of a tangent field](local-index-of-a-tangent-field.md)
- [Distance from the centre of a normal ball](../../../riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/radial-minimisation/distance-from-the-centre.md)
- [Outward-first boundary orientation](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/outward-first-boundary-orientation.md)
- [Pullback of differential forms](../../../differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-complex-and-cohomology.md)
- [Integration of a top form](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/integral-of-a-compactly-supported-top-form.md)

## Proof depends on

- [Normal neighbourhoods](../../../riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/normal-coordinates/differential-at-zero.md)
- [Fibre integral of Chern’s angular form](chern-angular-fibre.md)
- [Mapping degree by integration](../../../differential-forms-and-integration/mapping-degree-by-integration/degree-as-integral-multiplier.md)
- [Transgression of the Euler form](chern-angular-differential.md)
- [Stokes’ theorem with boundary](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)

## Expansion

Separate the local index formula on a ball with one zero from the vanishing of the integral of the Euler form over the shrinking ball.

## Sources

- Zhaohu Nie, [*Secondary Chern-Euler class for general submanifold*](https://arxiv.org/abs/0906.3908v2), arXiv:0906.3908v2 (2009), §1, (7)–(9), and §3, Theorem 3(a)–(b), (25)–(26), the limit following (28) and (29), pp. 6–8 (on the connected component, with singular set $\{p\}$). The arXiv listing, read 2026-12-20, reports acceptance by the Canadian Mathematical Bulletin.
- Zhaohu Nie, [*Secondary Chern-Euler forms and the Law of Vector Fields*](https://arxiv.org/abs/0909.4754v2), arXiv:0909.4754v2 (2010), §1, pp. 1–2, (1.5), §2, p. 4, (2.8)–(2.12) (the sphere term for a single zero), and §3, p. 5, boundary convention before (3.1).
- Yin Li, [*The Gauss-Bonnet-Chern Theorem on Riemannian Manifolds*](https://arxiv.org/abs/1111.4972v4), arXiv:1111.4972v4 (2011), survey, §2.2, Definitions 2.2.1–2.2.3 and (7), p. 7 (degree convention).
