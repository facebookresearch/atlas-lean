# Geometric and dynamic optimal transport

Foundations of optimal transport geometry and fluid dynamics: Monge problem, $c$-transforms and $c$-cyclical monotonicity, Kantorovich duality attainment, 1D rearrangement, Brenier polar factorization, Monge–Ampère and Caffarelli regularity, McCann displacement interpolation, continuity equations, Ambrosio superposition, Benamou–Brenier fluid dynamics, $AC^2$ curves, Otto calculus, and Hamilton–Jacobi duality.

## Monge problem, cyclical monotonicity, and duality

- [Monge optimal transport problem and transport maps](monge-optimal-transport-problem.md)
- [$c$-transform and $c$-concave potentials](c-transform-and-c-concave-functions.md)
- [$c$-cyclical monotonicity of transport plan supports](c-cyclical-monotonicity.md)
- [Rockafellar–Rüschendorf characterization of $c$-cyclical monotonicity](rockafellar-ruschendorf-c-cyclical-monotonicity.md)
- [Kantorovich duality attainment and $c$-cyclical monotonicity optimality](kantorovich-duality-attainment-and-cyclical-monotonicity.md)
- [One-dimensional monotone rearrangement and quantile representation of $W_p$](one-dimensional-monotone-rearrangement.md)

## Polar factorization, Monge–Ampère, and displacement interpolation

- [Brenier's polar factorization theorem for vector fields](brenier-polar-factorization-vector-fields.md)
- [Monge–Ampère equation for Brenier's convex potential](monge-ampere-equation-for-brenier-potential.md)
- [McCann's displacement interpolation of probability measures](mccann-displacement-interpolation.md)
- [Displacement interpolation is a constant-speed Wasserstein geodesic](wasserstein-constant-speed-geodesics.md)
- [McCann's displacement convexity theorem for internal energy functionals](mccann-displacement-convexity-theorem.md)
- [Displacement convexity of potential and interaction energies](interaction-and-potential-displacement-convexity.md)

## Caffarelli regularity for quadratic transport

Let $n\ge2$. For bounded open sets $X,Y\subseteq\mathbb R^n$ and probability densities bounded above and away from zero, convexity of $Y$ gives the measure equation and strict convexity of the Brenier potential $u$ inside $X$ (on each segment contained in $X$). The local Hölder estimate for $T=\nabla u$ is a local $C^{1,\beta}$ estimate for $u$ for some $0<\beta<1$. With $\alpha$-Hölder densities, $0<\alpha<1$, the interior conclusion is $u\in C^{2,\alpha}_{\mathrm{loc}}(X)$ and $T$ is a $C^{1,\alpha}_{\mathrm{loc}}$ diffeomorphism onto its image.

- [Monge–Ampère measure of a convex function](monge-ampere-measure.md)
- [Aleksandrov solution of the Monge–Ampère equation](aleksandrov-solution.md)
- [The Aleksandrov equation for transport to a convex target](brenier-aleksandrov-equation.md)
- [Normalized convex domain](normalized-convex-domain.md)
- [Affine rescaling of Monge–Ampère sections](affine-normalization-of-sections.md)
- [Caffarelli's localization of contact sets](localization-of-contact-sets.md)
- [Strict convexity and gradient regularity with zero boundary data](normalized-interior-gradient-regularity.md)
- [Interior gradient regularity under strict convexity](interior-gradient-of-strictly-convex-solutions.md)
- [Comparison of subgradient images for ordered convex functions](comparison-of-subgradient-images.md)
- [Comparison principle for Monge–Ampère measures](aleksandrov-comparison-principle.md)
- [Interior Schauder estimate on a normalized domain](interior-schauder-for-monge-ampere.md)
- [Higher integrability of the Hessian on a normalized domain](higher-integrability-for-monge-ampere.md)
- [Interior regularity of Brenier maps with convex target](interior-regularity-of-brenier-maps.md)
- [Interior regularity of Brenier maps for Hölder densities](interior-holder-data-for-brenier-maps.md)

For two uniformly convex $C^2$ domains the corresponding boundary conclusions are $u\in C^{1,\beta}(\overline X)$ for bounded positive densities as above and $u\in C^{2,\alpha}(\overline X)$ for densities $\alpha$-Hölder up to the boundary. In the latter case $T:\overline X\to\overline Y$ is a $C^{1,\alpha}$ diffeomorphism. The prescribed gradient image estimate below concerns one given right hand side. The transport results allow both densities to vary.

- [Centered section at a boundary point](centered-boundary-section.md)
- [Obliqueness at corresponding boundary points](obliqueness-for-the-gradient-image-condition.md)
- [Derivative comparison for solutions of determinant one](constant-determinant-derivative-comparison.md)
- [Global second derivative regularity with prescribed gradient image](global-regularity-for-the-gradient-image-condition.md)
- [Hölder continuity of Brenier maps up to the boundary](boundary-holder-continuity-of-brenier-maps.md)
- [Boundary differentiability of Brenier maps for Hölder densities](boundary-gradient-regularity-for-holder-densities.md)
- [The reverse quadratic transport map is the almost everywhere inverse](reverse-quadratic-transport.md)
- [Continuous equality on a set contained in the closure of its interior](continuous-equality-from-almost-everywhere-equality.md)
- [Global transport diffeomorphism on smooth uniformly convex domains](global-diffeomorphism-for-smooth-uniformly-convex-domains.md)

### References for the regularity results

- G. De Philippis and A. Figalli, [*The Monge–Ampère equation and its link to optimal transportation*](https://arxiv.org/pdf/1310.6167v1), Bull. Amer. Math. Soc. 51 (2014), arXiv:1310.6167v1, §3.2, Theorem 3.3 and proof, pp. 25–27, and §3.4, Theorem 3.6, p. 30.
- T. Miura and F. Otto, [*Sharp boundary $\varepsilon$-regularity of optimal transport maps*](https://arxiv.org/pdf/2002.08668v2), Adv. Math. 381 (2021), arXiv:2002.08668v2, §1, pp. 3–4, discussion of global regularity.

### Further reading

- L. A. Caffarelli, [*A localization property of viscosity solutions to the Monge–Ampère equation and their strict convexity*](https://doi.org/10.2307/1971509), Ann. of Math. 131(1) (1990), 129–134 (not read; unverified).
- L. A. Caffarelli, [*The regularity of mappings with a convex potential*](https://doi.org/10.1090/S0894-0347-1992-1124980-8), J. Amer. Math. Soc. 5(1) (1992), 99–104 (not read; unverified).
- L. A. Caffarelli, [*Boundary regularity of maps with convex potentials*](https://doi.org/10.1002/cpa.3160450905), Comm. Pure Appl. Math. 45(9) (1992), 1141–1151 (not read; unverified).
- L. A. Caffarelli, [*Boundary regularity of maps with convex potentials*, part II](https://doi.org/10.2307/2118564), Ann. of Math. 144(3) (1996), 453–496 (not read; unverified).
- A. Figalli, [*The Monge–Ampère Equation and Its Applications*](https://doi.org/10.4171/170), EMS, 2017: Chapter 4, Theorems 4.10 and 4.14 (not read; unverified).

## Dynamic fluid formulation and Wasserstein differential geometry

- [Weak solutions of the continuity equation in probability spaces](continuity-equation-weak-solutions.md)
- [Gaussian smoothing of the continuity equation](gaussian-smoothing-of-the-continuity-equation.md)
- [Flow laws for Gaussian regularizations](flow-laws-for-gaussian-regularizations.md)
- [Tightness and marginals of regularized flow laws](tightness-of-regularized-flow-laws.md)
- [Characteristics of a narrow limit of regularized flow laws](characteristics-of-limit-flow-laws.md)
- [Ambrosio's superposition principle for the continuity equation](superposition-principle-continuity-equation.md)
- [Benamou–Brenier kinetic action functional](benamou-brenier-action-functional.md)
- [Benamou–Brenier dynamic fluid formulation of $W_2^2$](benamou-brenier-dynamic-formulation.md)
- [Characterization of $AC^2$ curves in Wasserstein space](absolutely-continuous-curves-in-wasserstein-space.md)
- [Otto's formal Riemannian tangent space and Wasserstein metric tensor](otto-riemannian-tangent-space-and-metric.md)
- [Hamilton–Jacobi duality for the Benamou–Brenier problem](kantorovich-potentials-from-hj-duality.md)

## Related topics

- [Optimal transport](../README.md): Monge–Kantorovich existence, Kantorovich duality, Brenier's theorem, Wasserstein distances, and JKO gradient flows.
- [Subdifferential calculus](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/README.md): convex subdifferentials underlying Brenier potentials and $c$-concavity.
- [Fenchel–Moreau theorem](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/README.md): convex conjugation and biconjugation duality.
