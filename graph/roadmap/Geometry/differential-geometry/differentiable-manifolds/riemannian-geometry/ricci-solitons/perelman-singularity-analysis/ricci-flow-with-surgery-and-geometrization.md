# Ricci flow with surgery, three-dimensional Poincaré conjecture, and geometrization

For every closed oriented smooth $3$-manifold, there exists a Ricci flow with surgery defined for all positive time with discrete surgery times; if the manifold is simply connected the flow becomes extinct in finite time, proving the three-dimensional Poincaré conjecture, and in general its thick–thin decomposition proves Thurston's geometrization theorem.

Let $M^3$ be a compact, connected, oriented smooth $3$-manifold without boundary equipped with a smooth Riemannian metric $g_0$.

1. (**Existence of Ricci flow with surgery.**) There exist positive nonincreasing surgery parameter functions $r(t)$ and $\delta(t)$ and a Ricci flow with surgery $(M(t), g(t))$ defined for all $t \in [0, \infty)$ whose surgery times $0 < T_1 < T_2 < \cdots$ have no finite accumulation point. At each singular time $T_k$, every connected component covered entirely by canonical neighborhoods is discarded (each is diffeomorphic to a spherical space form $S^3 / \Gamma$, $S^2 \times S^1$, or $\mathbb{RP}^3 \# \mathbb{RP}^3$), and along $\delta(T_k)$-necks separating the remaining high-curvature horns from the bounded-curvature core, the necks are excised and smoothly capped with rescaled standard solutions while preserving $\kappa$-noncollapsing, Hamilton–Ivey pinching, and the canonical neighborhood property.
2. (**Finite-time extinction and the $3$-dimensional Poincaré conjecture.**) If $M^3$ is simply connected (more generally, if its prime decomposition contains no aspherical summand), then the Ricci flow with surgery becomes extinct in finite time ($M(t) = \varnothing$ for $t \ge T_{\mathrm{ext}}$). Reversing the finite sequence of topological surgeries expresses $M^3$ as a connected sum of spherical space forms and $S^2 \times S^1$ factors; hence every closed simply connected smooth $3$-manifold is diffeomorphic to $S^3$.
3. (**Thurston's geometrization theorem.**) For any closed oriented smooth $3$-manifold $M^3$, as $t \to \infty$ the rescaled metric $t^{-1} g(t)$ decomposes into a thick part converging to a finite collection of complete finite-volume hyperbolic $3$-manifolds (whose cuspidal tori are incompressible in $M(t)$) and a collapsed thin part that is a graph manifold, yielding a decomposition of $M^3$ along spheres and incompressible tori into geometric pieces.

## Depends on

- [Perelman's canonical neighborhood theorem in dimension three](perelman-canonical-neighborhood-theorem.md)
- [Hamilton's theorem on three-manifolds with positive Ricci curvature](../ricci-flow-and-perelman-monotonicity/hamilton-three-manifold-theorem.md)
- [Hamilton–Ivey pinching estimate and three-dimensional Ricci pinching](../ricci-flow-curvature-and-kahler/hamilton-ivey-pinching-estimate.md)

## Proof depends on

- [Perelman's canonical neighborhood theorem in dimension three](perelman-canonical-neighborhood-theorem.md)
- [Perelman's reduced distance and monotonicity of reduced volume](perelman-reduced-distance-and-volume-monotonicity.md)
- [Hamilton's theorem on three-manifolds with positive Ricci curvature](../ricci-flow-and-perelman-monotonicity/hamilton-three-manifold-theorem.md)
- [Perelman's no local collapsing theorem for Ricci flow](../ricci-flow-and-perelman-monotonicity/perelman-no-local-collapsing.md)

## Expansion

A complete expansion should decompose the proof into:

1. Construction and uniqueness of the standard rotationally symmetric Ricci flow solution on $\mathbb{R}^3$ and quantitative cutoff gluing estimates on $\delta$-necks.
2. A priori persistence of Hamilton–Ivey pinching, $\kappa$-noncollapsing (via $\mathcal{L}$-geodesics avoiding surgery caps), and canonical neighborhoods across surgeries, ensuring finiteness of surgeries on every bounded interval $[0, T]$.
3. Finite-time extinction for simply connected $3$-manifolds (more generally closed oriented $3$-manifolds whose prime decomposition has no aspherical summand) via width decay of $2$-sphere sweepouts tied to nontrivial $\pi_3$ (Perelman; Colding–Minicozzi 2005).
4. Long-time thick–thin decomposition of $t^{-1} g(t)$ as $t \to \infty$: hyperbolic convergence on the thick part (via Hamilton's minimal-volume and Perelman's monotonicity) and collapsing with locally bounded curvature on the thin part producing graph-manifold structure along incompressible tori.

## Sources

- B. Kleiner and J. Lott, [*Notes on Perelman's papers*](https://doi.org/10.2140/gt.2008.12.2587), Geom. Topol. 12 (2008), 2587–2855, §§55–93.
- J. Morgan and G. Tian, [*Ricci Flow and the Poincaré Conjecture*](https://bookstore.ams.org/cmim-3), AMS Clay Mathematics Monographs 3, 2007, Chs. 13–19.
- T. H. Colding and W. P. Minicozzi II, [*Estimates for the extinction time for the Ricci flow on certain 3-manifolds and a question of Perelman*](https://doi.org/10.1090/S0894-0347-05-00486-8), J. Amer. Math. Soc. 18 (2005), 561–569, Theorem 1.2.
- L. Bessières, G. Besson, M. Boileau, S. Maillot, and J. Porti, [*Geometrisation of 3-Manifolds*](https://doi.org/10.4171/082), EMS Tracts in Mathematics 13, 2010, Chs. 1–10.
