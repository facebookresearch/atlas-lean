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

Here $|A|$ is Lebesgue volume and $\mathcal H^{n-1}$ is normalized Hausdorff measure, giving ordinary Euclidean surface area. The collar includes all exterior components adjacent to the boundary but no part of $\Omega$.

## Depends on

- [Has Smooth Boundary](../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md)
- [Euclidean Volume](../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Normalized Hausdorff measure](../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/normalized-hausdorff-measure.md)

## Proof depends on

- [Outward normal coordinates on a thin exterior collar](outward-normal-coordinates-on-a-thin-collar.md)
- [Change of variables on an injective differentiable image](../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md)
- [Fubini's theorem for iterated integrals](../integration/iterated-integrals/integral-integral-swap.md)

## Expansion

Supply the surface area formula on injective graph charts with density $\sqrt{\det((DY)^T DY)}$ for a parametrization $Y$. Use disjoint measurable pieces of a finite chart cover to express the collar volume as the integral of the normal Jacobian against surface area times $dt$ on $\partial\Omega\times(0,\varepsilon)$. Include finiteness of surface area and the estimate for the error after division by $\varepsilon$.

## Sources

- Daniel Cibotaru and Jorge de Lira, *A Note on the Area and Coarea Formulas*, [arXiv:1305.2968v1](https://arxiv.org/pdf/1305.2968v1), 13 May 2013, §4, Theorem 4.1, p. 10 (area formula); §5, Lemma 5.1, Remark 5.2 and Theorem 5.3 with its proof, pp. 14–16, specialized to the Euclidean unit ball. The normal coordinates on p. 15 are restricted here to the open interval of distances.
- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026 (PDF of 20 September 2026), [§3.1, Remark 3.9, p. 68](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=71) for this strict exterior layer.
