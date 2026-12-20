# Area variation with the boundary held fixed

Let $X$ immerse a compact smooth surface with smooth boundary in Euclidean three-space. Measure area on the parameter surface with its induced metric, so distinct sheets count separately. A variation is a smooth family of immersions $X_t$ with $X_0=X$ and $X_t=X$ on the boundary. Only the normal component of its velocity $V=\partial_t X_t|_0$ contributes to the derivative of the total area.

The cancellation works for densities, including on a nonorientable parameter surface. Split $V^\top$ by a smooth partition of unity in interior and boundary charts. In each chart the divergence times the area density is $\sum_i\partial_i(\sqrt{\det g}\,(V^\top)^i)$ in the coordinate density. Apply this identity to each localised field: integration in the $i$th variable leaves only a boundary value, zero because the velocity vanishes there. Summing the localised divergences recovers the original one.

## Expansion

- In local coordinates set $g_{ij}=\langle X_i,X_j\rangle$ and $b_{ij}=\langle X_{ij},N\rangle$ for a local unit normal $N$. The averaged scalar $H=\tfrac12 g^{ij}b_{ij}$ (summed indices) changes sign with $N$, but $HN$ does not. For the gradient normal of a regular defining function the level-set convention takes the trace of $+dN$, so that trace equals $-2H$.
- Differentiating the area density gives $\partial_t dA_t|_0=(\operatorname{div}_S V^\top-2\langle HN,V\rangle)dA$: differentiating $\sqrt{\det g_t}$ contracts $\partial_t g_{ij}$ with $\tfrac12 g^{ij}$, and differentiating $\langle N,X_i\rangle=0$ gives the normal term. The tangential divergence need not vanish pointwise.
- For a boundary-fixed variation the integral of that divergence is the boundary flux of $V^\top$, which vanishes. Hence $A'(0)=-2\int_S\langle HN,V\rangle\,dA$. The same computation on a compact patch applies to variations supported in its interior, without varying the rest of a noncompact surface.
- Stationarity for every such variation is equivalent to $HN=0$ in the interior. For the nontrivial direction take a compactly supported velocity $\eta N$ on an interior chart: if $H$ is nonzero there, a nonnegative bump supported where its sign is constant detects it. Extend $\eta N$ by zero off the chart and take $X_t=X+t\eta N$; rank two persists for sufficiently small $|t|$ by compactness of the support. No global choice of normal is needed.
- A smooth area minimiser for a prescribed boundary is stationary, since both signs of the variation parameter are allowed. The first derivative test alone does not compare its area with that of other spanning surfaces. Nor is minimality flatness: at a minimal point the principal curvatures are $k,-k$, so their product is $-k^2$, not necessarily zero.

## Depends on

- [Second form of a regular level set](../curvature-of-regular-level-sets/level-set-second-fundamental-form.md)
- [Trace for the gradient normal](../curvature-of-regular-level-sets/level-set-mean-curvature.md)
- [The induced volume measure and its coordinate density](../../../../differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)

## Proof depends on

- [Smooth partitions of unity on a manifold with boundary](../../../../differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md) (localise the tangential divergence and choose interior normal tests)
- [Interchanging the coordinate integrations](../../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): first use the product-integral form of Fubini on the compactly supported density in each chart, extended by zero outside its coordinate domain, then take the differentiating coordinate first. At a boundary chart this coordinate ranges over a half-line when it is transverse to the boundary.

## Sources

- The mathlib Community, [Fubini’s product-integral formulas](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Prod.lean#L438-L468), for the equality of a product integral with either iterated integral of an integrable function.
- Frédéric Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf), M2, 2026–27, §3.6.6, pp. 322–325, especially Theorem 3.56. Its vector is the full trace and its variations are compactly supported ambient flows; the calculation here uses the induced metric of a surface variation with fixed boundary.
- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), M1, 2025–26, §8.5, pp. 336–338 (boundary constraint and averaged scalar).
- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry? Curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), §10C–D, pp. 93–94 (product versus sum of principal curvatures, and the sign of the shape operator).
