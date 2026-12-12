# Worked capstone: round 2-sphere curvature, Gauss–Bonnet, and Bonnet–Myers sharpness

On the round 2-sphere $S^2(R)$ of radius $R > 0$, the Gaussian curvature is constant $K = 1/R^2$, the area is $4\pi R^2$, the total curvature is $\int_{S^2(R)} K\,dA = 4\pi = 2\pi\chi(S^2)$ independently of $R$, and the intrinsic diameter is $\pi R = \pi/\sqrt{K}$, attaining exact equality in the Bonnet–Myers bound.

Let $R > 0$ and let $S^2(R) = \{x \in \mathbb{R}^3 : \|x\| = R\}$ carry the induced round Riemannian metric $g_R$, written in spherical coordinates $(\theta, \phi) \in (0, \pi) \times (0, 2\pi)$ as $g_R = R^2(d\theta^2 + \sin^2\theta\,d\phi^2)$. Then:

**Curvature.** At every point $p \in S^2(R)$, the sectional (Gaussian) curvature is constant $K = 1/R^2 > 0$, and the Ricci tensor satisfies $\operatorname{Ric}_{g_R} = (2 - 1) K g_R = (1/R^2) g_R$.

**Area and Gauss–Bonnet invariance.** The Riemannian area element is $dA = R^2 \sin\theta\,d\theta\,d\phi$, giving

$$\mathrm{Area}(S^2(R)) = \int_0^{2\pi} \int_0^{\pi} R^2 \sin\theta\,d\theta\,d\phi = 4\pi R^2, \qquad \iint_{S^2(R)} K\,dA = \frac{1}{R^2}\cdot 4\pi R^2 = 4\pi = 2\pi\chi(S^2),$$

independent of $R > 0$ (since $\chi(S^2) = 2$).

**Intrinsic diameter and Bonnet–Myers sharpness.** Every minimizing geodesic on $S^2(R)$ is an arc of a great circle, and for all $p, q \in S^2(R)$ the intrinsic distance is

$$d_{S^2(R)}(p, q) = R \arccos\!\left(\frac{\langle p, q \rangle}{R^2}\right) \in [0, \pi R],$$

attaining its maximum $\pi R$ precisely on antipodal pairs $q = -p$. With $K_{\min} = 1/R^2 > 0$, the Bonnet–Myers theorem gives $\operatorname{diam}(S^2(R)) \le \pi/\sqrt{K_{\min}} = \pi R$, so $S^2(R)$ achieves exact equality $\operatorname{diam}(S^2(R)) = \pi R = \pi/\sqrt{K}$, demonstrating sharpness of both Bonnet–Myers and Cheng's rigidity theorem.

## Depends on

- [Round Sphere Metric](../../conformal-classes-of-riemannian-metrics/round-sphere-metric.md)
- [Curves with radial acceleration on a sphere parametrise great circles](../../geodesics-of-the-round-sphere/eq-great-circle-curve.md)
- [Sectional curvature](../../curvature-of-riemannian-manifolds/sectional-curvature.md)
- [Ricci curvature](../../curvature-of-riemannian-manifolds/ricci.md)
- [Bonnet–Myers theorem](bonnet-myers-theorem.md)
- [Cheng's maximal diameter rigidity theorem](cheng-maximal-diameter-theorem.md)

## Proof depends on

- [Round Sphere Metric](../../conformal-classes-of-riemannian-metrics/round-sphere-metric.md)
- [Curves with radial acceleration on a sphere parametrise great circles](../../geodesics-of-the-round-sphere/eq-great-circle-curve.md)
- [Riemannian volume](../../riemannian-volume/riemannian-volume.md)
- [Bonnet–Myers theorem](bonnet-myers-theorem.md)

## Sources

- J. M. Lee, [*Introduction to Riemannian Manifolds*](https://doi.org/10.1007/978-3-319-91755-9), 2nd ed., Springer GTM 176, 2018, Ch. 8 (Example 8.21), Ch. 9 (Theorem 9.3), and Ch. 11 (Theorem 11.8).
- M. P. do Carmo, [*Riemannian Geometry*](https://doi.org/10.1007/978-1-4757-2201-7), Birkhäuser, 1992, Ch. 9, §3.
