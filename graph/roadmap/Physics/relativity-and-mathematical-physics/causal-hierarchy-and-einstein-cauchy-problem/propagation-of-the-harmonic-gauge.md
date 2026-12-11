# Propagation of the harmonic gauge

A solution of the reduced Einstein equations whose initial data satisfy the vacuum constraints and the wave-coordinate condition keeps the wave-coordinate condition, and so solves the vacuum Einstein equations, throughout the domain of dependence of the initial slice.

## Statement

Let $U \subseteq \mathbb{R}^{n+1}$ ($n \ge 3$) carry coordinates $(x^0, x^1, \dots, x^n)$ and a smooth Lorentzian metric $g$ of signature $(-, +, \dots, +)$ with Christoffel symbols $\Gamma^\lambda_{\mu\nu}$. Define the **wave-coordinate (harmonic-gauge) functions**

$$
\Gamma^\lambda = g^{\alpha\beta} \Gamma^\lambda_{\alpha\beta} = -\Box_g x^\lambda \qquad (\lambda = 0, \dots, n).
$$

Let $\operatorname{Ric}^{(h)}_{\mu\nu}(g)$ be the reduced Ricci operator of the [harmonic-gauge decomposition](harmonic-gauge-reduced-einstein-equations.md). Suppose $g$ is a smooth globally hyperbolic solution on $U$ of the **reduced Einstein equations** $\operatorname{Ric}^{(h)}_{\mu\nu}(g) = 0$ whose $x^0 = 0$ slice $\Sigma_0$ is a Cauchy hypersurface on which (a) the initial data satisfy the vacuum Einstein constraints and (b) $\Gamma^\lambda|_{\Sigma_0} = 0$. Then $\partial_0 \Gamma^\lambda|_{\Sigma_0} = 0$ follows from the constraints, and the contracted Bianchi identity $\nabla^\mu G_{\mu\nu} = 0$ implies that $\Gamma^\lambda$ solves a homogeneous linear wave system

$$
g^{\alpha\beta}\partial_\alpha \partial_\beta \Gamma^\lambda + B^{\lambda\alpha}_\sigma \partial_\alpha \Gamma^\sigma + C^\lambda_\sigma \Gamma^\sigma = 0.
$$

By energy uniqueness for linear wave equations, $\Gamma^\lambda \equiv 0$ throughout the domain of dependence of $\Sigma_0$, so $\operatorname{Ric}(g) = 0$ there.

## Depends on

- [Harmonic-gauge decomposition of the Ricci tensor](harmonic-gauge-reduced-einstein-equations.md)
- [Vacuum Einstein constraint equations on a spacelike slice](einstein-constraint-equations.md)
- [Lorentzian causal hierarchy of spacetimes](lorentzian-causal-hierarchy.md)
- [Cauchy hypersurfaces](../lorentzian-geometry-and-causal-structure/is-cauchy-hypersurface.md)

## Proof depends on

- [Harmonic-gauge decomposition of the Ricci tensor](harmonic-gauge-reduced-einstein-equations.md)
- [Vacuum Einstein constraint equations on a spacelike slice](einstein-constraint-equations.md)
- [Contracted Bianchi identity and local stress-energy conservation](../../physical-cosmology/general-relativity-foundations/contracted-bianchi-conservation.md)

## Sources

- Y. Fourès-Bruhat, "Théorème d'existence pour certains systèmes d'équations aux dérivées partielles non linéaires", *Acta Mathematica* 88 (1952), 141–225. https://doi.org/10.1007/BF02392131, §§IV–V (wave coordinates, reduced hyperbolic Einstein equations, and propagation of harmonic gauge).
- H. Ringström, *The Cauchy Problem in General Relativity*, ESI Lectures in Mathematics and Physics, European Mathematical Society, 2009. https://doi.org/10.4171/053, Chapter 14, §§14.2–14.3, Lemmas 14.3 and 14.5 (reduced Einstein equations and constraint propagation).
- Y. Choquet-Bruhat, *General Relativity and the Einstein Equations*, Oxford Mathematical Monographs, Oxford University Press, 2009. https://doi.org/10.1093/acprof:oso/9780199230723.001.0001, Chapter VI, §§6–7 (harmonic gauge and Bianchi propagation).
