# Nonlinear stability of slowly rotating Kerr black holes

Small vacuum initial-data perturbations of a slowly rotating Kerr black hole ($|a|/M \ll 1$) evolve to an exterior that has a complete future null infinity, is regular up to a smooth future event horizon, and converges quantitatively to a nearby Kerr black hole.

Let $(M_0, a_0)$ be subextremal Kerr black-hole parameters with $M_0 > 0$ and sufficiently small dimensionless angular momentum $|a_0| / M_0 \le \varepsilon_0 \ll 1$. Consider a smooth vacuum Einstein initial data set $(\Sigma_0, \bar g, k)$ satisfying the Hamiltonian and momentum constraints on the exterior of a marginally trapped sphere that is $\varepsilon$-close (in a sufficiently high weighted Sobolev norm) to the induced data of Kerr $(M_0, a_0)$.

**Theorem (Klainerman–Szeftel 2023; polarized Schwarzschild case Klainerman–Szeftel 2020).** There exist constants $\varepsilon_0 > 0$ and $\varepsilon_1 > 0$ such that whenever $|a_0|/M_0 \le \varepsilon_0$ and the initial perturbation norm is at most $\varepsilon \le \varepsilon_1$, the maximal globally hyperbolic vacuum development $(M^*, g^*)$ of $(\Sigma_0, \bar g, k)$ contains a black-hole exterior region $\mathcal{R}$ bounded to the future by a complete future null infinity $\mathcal{I}^+$ and a smooth future event horizon $\mathcal{H}^+$ such that:

1. The future null infinity $\mathcal{I}^+$ is complete, and $g^*$ is regular on $\mathcal{R}$ up to and including the future event horizon $\mathcal{H}^+$ (no naked singularities form outside $\mathcal{H}^+$).
2. There exist final Kerr parameters $(M_f, a_f)$ with $|M_f - M_0| + |a_f - a_0| \lesssim \varepsilon$ such that the metric $g^*$, connection coefficients, and curvature on $\mathcal{R}$ converge quantitatively (at inverse-polynomial rates in retarded/advanced time) to the Kerr metric $g_{M_f, a_f}$.

## Depends on

- [Linear stability of the Schwarzschild exterior to gravitational perturbations](linear-stability-of-schwarzschild-metric.md)
- [Global nonlinear stability of Minkowski spacetime](christodoulou-klainerman-minkowski-stability.md)
- [Choquet-Bruhat–Geroch maximal globally hyperbolic development](../causal-hierarchy-and-einstein-cauchy-problem/choquet-bruhat-geroch-maximal-globally-hyperbolic-development.md)
- [Kerr horizons and extremality](../../physical-cosmology/rotating-black-holes/kerr-horizons-and-extremality.md)
- [Kerr metric in Boyer–Lindquist coordinates](../../physical-cosmology/rotating-black-holes/kerr-metric-boyer-lindquist.md)
- [Vacuum Einstein constraint equations on a spacelike slice](../causal-hierarchy-and-einstein-cauchy-problem/einstein-constraint-equations.md)

## Proof depends on


- [Linear stability of the Schwarzschild exterior to gravitational perturbations](linear-stability-of-schwarzschild-metric.md)
- [Global nonlinear stability of Minkowski spacetime](christodoulou-klainerman-minkowski-stability.md)
- [Hawking mass of a spacelike sphere](hawking-mass-of-a-sphere.md)
- [Approximate degree-one basis on a sphere](approximate-degree-one-sphere-modes.md)
- [Scalar degree-one moments on a sphere](degree-one-sphere-moments.md)

## Expansion

1. Use the Hawking mass and degree-one mode data to formulate the generally covariant modulated (GCM) conditions. The precise sphere and hypersurface conditions, their existence and construction, and the identification of the final Kerr mass, angular momentum, and center-of-mass frame along the nonlinear evolution remain to be established in this decomposition.
2. Derive the nonlinear generalized Regge–Wheeler and Teukolsky equations on perturbations of slowly rotating Kerr, including the quadratic error structure.
3. Establish the bootstrap Morawetz, red-shift, and $r^p$-weighted energy hierarchy for curvature and Ricci coefficients.
4. Prove the continuity extension of the spacetime slab, construct the smooth future event horizon $\mathcal H^+$ and the future null infinity $\mathcal I^+$, and establish completeness of $\mathcal I^+$ and regularity of the exterior up to $\mathcal H^+$.
5. Prove quantitative convergence of the metric, connection coefficients, and curvature to the final Kerr member $g_{M_f,a_f}$.

## Sources

- S. Klainerman and J. Szeftel, "Kerr stability for small angular momentum", *Pure and Applied Mathematics Quarterly* 19 (2023), 791–1678. https://doi.org/10.4310/PAMQ.2023.v19.n3.a1, Theorem 1.1 (nonlinear stability of Kerr for small angular momentum $|a|/M \ll 1$).
- E. Giorgi, S. Klainerman and J. Szeftel, "Wave equations estimates and the nonlinear stability of slowly rotating Kerr black holes", *Pure and Applied Mathematics Quarterly* 20 (2024), 2865–3849. https://doi.org/10.4310/pamq.241128023033, Theorem 1.1 (wave equations estimates completing the nonlinear stability of slowly rotating Kerr).
- D. Shen, "Construction of GCM hypersurfaces in perturbations of Kerr", *Annals of PDE* 9 (2023), article 11. https://doi.org/10.1007/s40818-023-00152-x, Theorem 1.1 (construction of GCM hypersurfaces in perturbations of Kerr).
- S. Klainerman and J. Szeftel, *Global Nonlinear Stability of Schwarzschild Spacetime under Polarized Perturbations*, Annals of Mathematics Studies 210, Princeton University Press, 2020. https://doi.org/10.1515/9780691218526, Theorem 1.1 (polarized axisymmetric nonlinear stability of Schwarzschild spacetime).
