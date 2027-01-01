# Euler integral on the complement of small balls

Let $(M,g)$ be a compact oriented smooth Riemannian manifold without boundary of dimension $n=2m\ge 2$. Let $e=\operatorname{Pf}(\Omega/(2\pi))$ be the Euler form of the Levi-Civita connection, with curvature matrix $\Omega$ in a positively oriented orthonormal frame and the input vector indexing the column. Let $V$ be a smooth tangent field with finite zero set $Z$. Write $s(x)=V(x)/\lVert V(x)\rVert_g$ on $M\setminus Z$ and let $\Pi$ be Chern’s angular form on the unit tangent bundle.

For sufficiently small $r>0$, take open metric balls $B_r(p)$ about $p\in Z$ with pairwise disjoint closures in normal neighbourhoods. Orient $M_r=M\setminus\bigcup_{p\in Z}B_r(p)$ by $M$, and orient each $S_r(p)=\partial B_r(p)$ as the boundary of the ball, not of $M_r$. Then

$$
\int_{M_r} e
=\sum_{p\in Z}\int_{S_r(p)}\bigl(s|_{S_r(p)}\bigr)^*\Pi,
\qquad
\lim_{r\downarrow 0}\int_{M_r} e=\int_M e.
$$

For $Z=\varnothing$ the sum is zero and $M_r=M$.

## Depends on

- [Euler form and Pfaffian](euler-class-and-pfaffian.md)
- [Levi-Civita connection](../../../riemannian-geometry/levi-civita-connection/levi-civita-exists-unique.md)
- [Curvature matrix in a local frame](curvature-two-form-and-bianchi-identity.md)
- [Chern’s angular form](chern-angular-form.md)
- [Smooth sections](../../smooth-sections-and-local-frames/smooth-section-of-a-vector-bundle/cn-section-of-a-fibre-bundle.md)
- [Distance from the centre of a normal ball](../../../riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/radial-minimisation/distance-from-the-centre.md)
- [Outward-first boundary orientation](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/outward-first-boundary-orientation.md)
- [Pullback of differential forms](../../../differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-complex-and-cohomology.md)
- [Integral of a compactly supported top form](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/integral-of-a-compactly-supported-top-form.md)

## Proof depends on

- [Transgression of the Euler form](chern-angular-differential.md)
- [Normal neighbourhoods](../../../riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/normal-coordinates/differential-at-zero.md)
- [Stokes’ theorem with boundary](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)
- [Dominated convergence](../../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

Separate the boundary formula for fixed radius from convergence of the top-form integrals as the removed balls shrink.

## Sources

- Yin Li, [*The Gauss-Bonnet-Chern Theorem on Riemannian Manifolds*](https://arxiv.org/abs/1111.4972v4), arXiv:1111.4972v4 (2011), survey, §3.2, pp. 12–13, and p. 17, (56) and the vanishing of the ball term immediately below it.
- Zhaohu Nie, [*Secondary Chern-Euler forms and the Law of Vector Fields*](https://arxiv.org/abs/0909.4754v2), arXiv:0909.4754v2 (2010), §1, pp. 1–2, (1.5), and §2, pp. 3–4, (2.2)–(2.12) (empty exterior boundary, with $d\Pi$ the negative pullback of the Euler form).
- Zhaohu Nie, [*Secondary Chern-Euler class for general submanifold*](https://arxiv.org/abs/0906.3908v2), arXiv:0906.3908v2 (2009), §1, (2)–(9), and §3, (28)–(29), p. 7 (sign of the transgression and boundary term). The arXiv listing, read 2026-12-20, reports acceptance by the Canadian Mathematical Bulletin.
