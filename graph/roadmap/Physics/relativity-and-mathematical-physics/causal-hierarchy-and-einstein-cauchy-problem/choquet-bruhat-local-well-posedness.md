# Choquet-Bruhat local well-posedness of the vacuum Einstein equations

Every smooth vacuum Einstein initial data set $(\Sigma, \bar g, k)$ satisfying the Hamiltonian and momentum constraints admits a globally hyperbolic vacuum development $(M, g)$ that is locally unique up to isometry.

Let $n \ge 3$ and let $(\Sigma, \bar g, k)$ be a smooth vacuum Einstein initial data set satisfying the Hamiltonian and momentum constraint equations on a connected smooth $n$-manifold $\Sigma$. A **globally hyperbolic vacuum development** of $(\Sigma, \bar g, k)$ is a smooth $(n+1)$-dimensional globally hyperbolic Lorentzian manifold $(M, g)$ with $\operatorname{Ric}(g) = 0$ together with a smooth embedding $\iota : \Sigma \hookrightarrow M$ such that $\iota(\Sigma)$ is a spacelike Cauchy hypersurface of $(M, g)$ whose induced metric and second fundamental form pull back to $\bar g$ and $k$.

**Theorem (Choquet-Bruhat 1952).**

1. **Existence:** Every smooth vacuum Einstein initial data set $(\Sigma, \bar g, k)$ admits a smooth globally hyperbolic vacuum development $(M, g, \iota)$.
2. **Local geometric uniqueness:** If $(M_1, g_1, \iota_1)$ and $(M_2, g_2, \iota_2)$ are two globally hyperbolic vacuum developments of the same initial data $(\Sigma, \bar g, k)$, then there exist a globally hyperbolic development $(M_0, g_0, \iota_0)$ of $(\Sigma, \bar g, k)$ and isometric embeddings $\psi_j : (M_0, g_0) \hookrightarrow (M_j, g_j)$ ($j = 1, 2$) such that $\psi_j \circ \iota_0 = \iota_j$.

## Depends on

- [Vacuum Einstein constraint equations on a spacelike slice](einstein-constraint-equations.md)
- [Lorentzian causal hierarchy of spacetimes](lorentzian-causal-hierarchy.md)
- [Cauchy hypersurfaces](../lorentzian-geometry-and-causal-structure/is-cauchy-hypersurface.md)
- [Harmonic-gauge decomposition of the Ricci tensor](harmonic-gauge-reduced-einstein-equations.md)
- [Propagation of the harmonic gauge](propagation-of-the-harmonic-gauge.md)

## Proof depends on

- [Harmonic-gauge decomposition of the Ricci tensor](harmonic-gauge-reduced-einstein-equations.md)
- [Propagation of the harmonic gauge](propagation-of-the-harmonic-gauge.md)

## Sources

- Y. Fourès-Bruhat, "Théorème d'existence pour certains systèmes d'équations aux dérivées partielles non linéaires", *Acta Mathematica* 88 (1952), 141–225. https://doi.org/10.1007/BF02392131, Theorem in §VI (local existence and uniqueness for the vacuum Einstein Cauchy problem).
- H. Ringström, *The Cauchy Problem in General Relativity*, ESI Lectures in Mathematics and Physics, European Mathematical Society, 2009. https://doi.org/10.4171/053, Chapter 14, Theorem 14.2 (local existence and local geometric uniqueness).
- Y. Choquet-Bruhat, *General Relativity and the Einstein Equations*, Oxford Mathematical Monographs, Oxford University Press, 2009. https://doi.org/10.1093/acprof:oso/9780199230723.001.0001, Chapter VI, §8, Theorem 8.3 (local Cauchy problem in harmonic gauge).
