# Choquet-Bruhat–Geroch maximal globally hyperbolic development

Every vacuum Einstein initial data set determines a unique maximal globally hyperbolic vacuum development into which every other globally hyperbolic development embeds isometrically.

Let $n \ge 3$ and let $(\Sigma, \bar g, k)$ be a smooth vacuum Einstein initial data set satisfying the Hamiltonian and momentum constraints on a connected smooth $n$-manifold $\Sigma$.

A globally hyperbolic vacuum development $(M^*, g^*, \iota^*)$ of $(\Sigma, \bar g, k)$ is **maximal** if for every globally hyperbolic vacuum development $(M, g, \iota)$ of $(\Sigma, \bar g, k)$, there exists a smooth isometric embedding $\psi : (M, g) \hookrightarrow (M^*, g^*)$ preserving time orientation such that $\psi \circ \iota = \iota^*$.

**Theorem (Choquet-Bruhat–Geroch 1969).** For every smooth vacuum Einstein initial data set $(\Sigma, \bar g, k)$:

1. There exists a maximal globally hyperbolic vacuum development $(M^*, g^*, \iota^*)$ of $(\Sigma, \bar g, k)$.
2. The maximal globally hyperbolic development is **unique up to unique isometry fixing the initial slice**: if $(M_1^*, g_1^*, \iota_1^*)$ and $(M_2^*, g_2^*, \iota_2^*)$ are both maximal globally hyperbolic vacuum developments, there is a unique time-orientation-preserving isometry $\Psi : (M_1^*, g_1^*) \xrightarrow{\sim} (M_2^*, g_2^*)$ satisfying $\Psi \circ \iota_1^* = \iota_2^*$.

The original proof applies Zorn's lemma to a set-theoretically bounded family of globally hyperbolic developments glued along common maximal common developments; Sbierski (2016) gave a direct constructive proof without Zorn's lemma. Whether $(M^*, g^*)$ is generically inextendible as a $C^2$ Lorentzian manifold is the classical formulation of the strong cosmic censorship conjecture.

## Depends on

- [Choquet-Bruhat local well-posedness of the vacuum Einstein equations](choquet-bruhat-local-well-posedness.md)
- [Vacuum Einstein constraint equations on a spacelike slice](einstein-constraint-equations.md)
- [Lorentzian causal hierarchy of spacetimes](lorentzian-causal-hierarchy.md)
- [Cauchy hypersurfaces](../lorentzian-geometry-and-causal-structure/is-cauchy-hypersurface.md)

## Proof depends on

- [Choquet-Bruhat local well-posedness of the vacuum Einstein equations](choquet-bruhat-local-well-posedness.md)

## Sources

- Y. Choquet-Bruhat and R. Geroch, "Global aspects of the Cauchy problem in general relativity", *Communications in Mathematical Physics* 14 (1969), 329–335. https://doi.org/10.1007/BF01645389, Theorem (existence and uniqueness of the maximal globally hyperbolic development).
- H. Ringström, *The Cauchy Problem in General Relativity*, ESI Lectures in Mathematics and Physics, European Mathematical Society, 2009. https://doi.org/10.4171/053, Chapter 16, Theorem 16.4 (complete proof of the Choquet-Bruhat–Geroch theorem).
- J. Sbierski, "On the existence of a maximal Cauchy development for the Einstein equations: a dezornification", *Annales Henri Poincaré* 17 (2016), 301–329. https://doi.org/10.1007/s00023-015-0401-5, Theorem 2.8 in the numbering of arXiv:1309.7591v3 (constructive proof without Zorn's lemma).
