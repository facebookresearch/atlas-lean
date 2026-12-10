# Local isometries of special cube complexes into RAAG Salvetti complexes

A compact locally $\mathrm{CAT}(0)$ cube complex $X$ is special if and only if $X$ admits a combinatorial local isometry $\varphi : X \to S_\Gamma$ into the Salvetti complex of a right-angled Artin group $A_\Gamma$ on a finite graph $\Gamma$, inducing an injective homomorphism $\pi_1(X) \hookrightarrow A_\Gamma$.

**Theorem (Haglund–Wise, Theorem 4.2).** For a compact locally $\mathrm{CAT}(0)$ cube complex $X$, the following two conditions are equivalent:

1. $X$ is a special cube complex.
2. There exists a finite simple graph $\Gamma$ and a combinatorial local isometry $\varphi : X \to S_\Gamma$ into the Salvetti complex of the right-angled Artin group $A_\Gamma$.

Moreover, when (1) holds, one may take $\Gamma$ to be the **crossing graph** of $X$, whose vertices are the (finitely many) hyperplanes of $X$ and whose edges join pairs of crossing hyperplanes. The proof uses that any local isometry between complete locally $\mathrm{CAT}(0)$ spaces lifts to an isometric embedding $\widetilde{\varphi}$ of universal covers $\widetilde{X} \hookrightarrow \widetilde{S}_\Gamma$ (Bridson–Haefliger, Proposition II.4.14), the induced map

$$
\varphi_* : \pi_1(X) \hookrightarrow \pi_1(S_\Gamma) = A_\Gamma
$$

is injective.

**Proof outline.** Given (2), pulling back the hyperplanes of $S_\Gamma$ (which are embedded, two-sided, not directly self-osculating, and non-inter-osculating because $S_\Gamma$ has one vertex and edges labeled by distinct generators) shows that $X$ inherits all four specialness conditions. Conversely, given (1), choose a transverse orientation on every hyperplane of $X$ (possible by two-sidedness) and map every oriented $1$-cell dual to hyperplane $H$ to the oriented loop $e_H$ in $S_\Gamma$ for the crossing graph $\Gamma$. No self-intersection ensures distinct coordinates of any $k$-cube map to distinct mutually crossing hyperplanes (spanning a $k$-clique of $\Gamma$), extending $\varphi$ cubically across all higher cubes. No direct self-osculation and no inter-osculation ensure that the induced map on every vertex link $\operatorname{Lk}(v, X) \to \operatorname{Lk}(x_0, S_\Gamma)$ is an embedding onto a full subcomplex, which is precisely the condition for $\varphi$ to be a local isometry.

## Depends on

- [Haglund–Wise special cube complexes](haglund-wise-special-cube-complex.md)
- [Right-angled Artin groups and the Salvetti complex](right-angled-artin-group-and-salvetti-complex.md)
- [Metric cube complexes and Gromov's link condition](metric-cube-complex-and-gromov-link-condition.md)

## Proof depends on

- [Haglund–Wise special cube complexes](haglund-wise-special-cube-complex.md)
- [Right-angled Artin groups and the Salvetti complex](right-angled-artin-group-and-salvetti-complex.md)
- [Metric convexity, uniqueness of geodesics, and CN inequality in CAT(0) spaces](../cat-0-geometry-and-flat-torus/cat-0-comparison-and-metric-convexity.md)

## Sources

- Frédéric Haglund and Daniel T. Wise, *Special cube complexes*, Geometric and Functional Analysis 17 (2008), 1551–1620, [DOI 10.1007/s00039-007-0629-4](https://doi.org/10.1007/s00039-007-0629-4), Section 4, Theorem 4.2.
- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [DOI 10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Chapter II.4, Proposition II.4.14.
