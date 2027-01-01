# One-sided collar volume and surface area

Let $n\ge2$ and let $\Omega\subset\mathbb R^n$ be a bounded domain with smooth boundary. For $\varepsilon>0$ set

$$
A_\varepsilon=\{x\in\mathbb R^n:0<\inf_{y\in\Omega}|x-y|<\varepsilon\}.
$$

Then

$$
\lim_{\varepsilon\downarrow0}\frac{|A_\varepsilon|}{\varepsilon}
=\mathcal H^{n-1}(\partial\Omega).
$$

Here $|A|$ is Lebesgue volume and $\mathcal H^{n-1}$ is normalized Hausdorff measure, giving ordinary Euclidean surface area. The collar is a strip on the complement side of each boundary component, including the boundaries of holes. It does not include the boundary itself.

## Depends on

- [Has Smooth Boundary](../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md)
- [Euclidean Volume](../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Normalized Hausdorff measure](../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/normalized-hausdorff-measure.md)

## Proof depends on

- [Change of variables on an injective differentiable image](../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md)
- [Fubini's theorem for iterated integrals](../integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)

## Expansion

Supply a uniform width on which the outward normal map $(y,t)\mapsto y+t\nu(y)$ parametrizes the exterior strip, with $\nu(y)$ the unit normal pointing out of $\Omega$ and $t$ the distance to $\Omega$. Establish uniqueness of the nearest boundary point and uniform convergence of the volume Jacobian to one as $t\downarrow0$.

Supply the surface area formula on injective graph charts with density $\sqrt{\det((DY)^T DY)}$ for a parametrization $Y$. Use disjoint measurable pieces of a finite chart cover to express the collar volume as the integral of the normal Jacobian against surface area times $dt$ on $\partial\Omega\times(0,\varepsilon)$. Include finiteness of surface area and the estimate for the error after division by $\varepsilon$.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University (PDF of 20 September 2026), [§3.1, Remark 3.9, pp. 67–68](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=70). The bounded smooth domain is specified on p. 67. The [last line of the displayed estimate for the cutoff, p. 68](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=71) gives the strict exterior strip limit with the same positive factor on both sides of the limit. The normal-coordinate proof remains to be supplied.
