# Local index from the direction of a tangent field

Let $V$ be a smooth tangent field with isolated zeros on a closed oriented Riemannian $n$-manifold $M$, $n\ge 2$. Fix a zero $p$. Off the zeros the field gives a section $s(x)=V(x)/\lVert V(x)\rVert$ of the unit tangent bundle $SM$.

Take a small closed coordinate ball $B$ centred at $p$ containing no other zero. Use a positively oriented orthonormal frame on a neighbourhood of $B$ to identify $SM|_B$ with $B\times S^{n-1}$, and let $\rho$ project this product to its sphere factor. Orient $\partial B$ and $S^{n-1}$ as boundaries of their respective balls, outward normal first. The **local index** at $p$ is the mapping degree

$$
\operatorname{ind}_p(V)=\deg\!\left(\rho\circ s|_{\partial B}:\partial B\longrightarrow S^{n-1}\right).
$$

## Depends on

- [Tangent bundle](../../tangent-bundles/tangent-bundle-is-a-vector-bundle.md)
- [Smooth sections](../../smooth-sections-and-local-frames/smooth-section-of-a-vector-bundle/cn-section-of-a-fibre-bundle.md)
- [Smooth local frames](../../smooth-sections-and-local-frames/smooth-section-of-a-vector-bundle/local-frame-on-a-set.md)
- [Unit tangent bundle](../../../riemannian-geometry/geodesic-flow/unit-tangent-bundle.md)
- [Smooth structure of the unit sphere](../../../standard-examples/spheres-as-smooth-manifolds/the-unit-sphere-is-an-analytic-manifold.md)
- [Outward-first boundary orientation](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/outward-first-boundary-orientation.md)
- [Mapping degree by integration](../../../differential-forms-and-integration/mapping-degree-by-integration/degree-as-integral-multiplier.md)

## Proof depends on

- [Homotopy invariance of mapping degree](../../../differential-forms-and-integration/mapping-degree-by-integration/degree-under-smooth-homotopy.md)

## Expansion

Give separate lemmas for independence of the choice of ball and of the oriented trivialization.

## Sources

- Yin Li, [*The Gauss-Bonnet-Chern Theorem on Riemannian Manifolds*](https://arxiv.org/abs/1111.4972v4), arXiv:1111.4972v4 (2011), survey, §2.2, p. 7, Definitions 2.2.1–2.2.3 and (7).
