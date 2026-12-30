# Area variation with the boundary held fixed

Let $X$ immerse a compact smooth surface with smooth boundary in Euclidean three-space. Measure area on the parameter surface with its induced metric, so distinct sheets count separately. A variation is a smooth family of immersions $X_t$ with $X_0=X$ and $X_t=X$ on the boundary. Only the normal component of its velocity $V=\partial_t X_t|_0$ contributes to the derivative of the total area.

The cancellation works for densities, including on a nonorientable parameter surface. Split $V^\top$ by a smooth partition of unity in interior and boundary charts. In each chart the divergence times the area density is $\sum_i\partial_i(\sqrt{\det g}\,(V^\top)^i)$ in the coordinate density. Apply this identity to each localised field: integration in the $i$th variable leaves only a boundary value, zero because the velocity vanishes there. Summing the localised divergences recovers the original one.

## Expansion

- For a boundary-fixed variation the integral of that divergence is the boundary flux of $V^\top$, which vanishes. Hence $A'(0)=-2\int_S\langle HN,V\rangle\,dA$. The same computation on a compact patch applies to variations supported in its interior, without varying the rest of a noncompact surface.
- Stationarity for every such variation is equivalent to $HN=0$ in the interior. For the nontrivial direction take a compactly supported velocity $\eta N$ on an interior chart: if $H$ is nonzero there, a nonnegative bump supported where its sign is constant detects it. Extend $\eta N$ by zero off the chart and take $X_t=X+t\eta N$; rank two persists for sufficiently small $|t|$ by compactness of the support. No global choice of normal is needed.

## Depends on

- [Local form of an immersion](../../../../differentiable-manifolds/differential-topology/immersions/immersion/immersion-at-a-point.md)
- [The shape operator for a local unit normal](../normal-derivative.md): $b_{ij}=\langle X_{ij},N\rangle$ uses $-dN$.
- [Mean curvature in surface coordinates](../metric-recovery.md): $H=\tfrac12\operatorname{tr}(g^{-1}b)$ for $g_{ij}=\langle X_i,X_j\rangle$. Reversing $N$ changes the sign of $H$ but not of $HN$.
- [Principal curvatures and the level-set sign](../quadratic-contact.md): $2H=k_1+k_2$, whereas the level-set trace for the same gradient normal is $-2H$.
- [Second form of a regular level set](../curvature-of-regular-level-sets/level-set-second-fundamental-form.md)
- [Trace for the gradient normal](../curvature-of-regular-level-sets/level-set-mean-curvature.md)
- [The induced volume measure and its coordinate density](../../../../differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)

## Proof depends on

- [First variation of the area density on one sheet](area-density-variation.md) (including the tangential divergence before integration)
- [Differentiation under an integral with a dominated derivative](../../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md) (for the area factors on compact chart supports)
- [Boundary flux of a tangent field on a surface](tangential-boundary-flux.md) (for the field localised to an embedded patch)
- [Smooth partitions of unity on a manifold with boundary](../../../../differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md) (localise the tangential divergence and choose interior normal tests)
- [Interchanging the coordinate integrations](../../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): first use the product-integral form of Fubini on the compactly supported density in each chart, extended by zero outside its coordinate domain, then take the differentiating coordinate first. At a boundary chart this coordinate ranges over a half-line when it is transverse to the boundary.
- [Nonnegative smooth tests with prescribed support bounds](../../../../../../Analysis/distributions/test-function-partition-of-unity.md) (one interior point and a neighbourhood on which $H$ has strict sign)
- [Persistence of injective differentials](../../../../differentiable-manifolds/derivatives/derivatives-and-tangent-maps-on-manifolds/eventually-injective-mfderiv.md) for the map $(t,p)\mapsto(t,X_t(p))$
- [The tube lemma for compact sets](../../../../../../Topology/compactness/generalized-tube-lemma.md) (one time interval for the whole support of the test)
- [Injective differential gives an immersion](../../../../differentiable-manifolds/differential-topology/immersions/immersion-at-of-injective-mfderiv.md) (on the interior chart where the normal test varies the map)
- [Fermat’s theorem at a local minimum](../../../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-s-theorem-at-a-local-minimum.md): stationarity is necessary for a smooth fixed-boundary area minimiser, not a comparison with other spanning surfaces.
- [Opposite nonzero principal curvatures on the catenoid](../../surfaces-of-revolution/curvature-models.md) (minimality without flatness)

## Sources

- Brian White, [*Lectures on Minimal Surface Theory*](https://arxiv.org/pdf/1308.3325v4#page=3), IAS/Park City Mathematics Institute lecture notes, 2016 revision, §1, pp. 3–6, especially Theorem 1 (fixed-boundary minimum test, first variation and boundary flux for a compact submanifold). The formula is used on individual embedded sheets, not on the image of a many-to-one immersion.
- Frédéric Paulin, *Groupes et géométries*, M2, 2026–27, 458-page version, §3.6.6, pp. 326–329, Theorem 3.57 (not read; unverified) (full-trace vector and first variation for compactly supported ambient flows).
- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=330), M1, 2025–26, §8.4.2, pp. 330–332, (54)–(56) and (61) (curvature conventions), and §8.5, pp. 337–338 (necessary condition for a graph minimiser and the catenoid example).
- The mathlib Community, [Fubini’s product-integral formulas](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Prod.lean#L438-L468), for the equality of a product integral with either iterated integral of an integrable function.
- Frédéric Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf), M2, 2026–27, §3.6.6, pp. 322–325, especially Theorem 3.56. Its vector is the full trace and its variations are compactly supported ambient flows; the calculation here uses the induced metric of a surface variation with fixed boundary.
- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), M1, 2025–26, §8.5, pp. 336–338 (boundary constraint and averaged scalar).
- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry? Curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), §10C–D, pp. 93–94 (product versus sum of principal curvatures, and the sign of the shape operator).
