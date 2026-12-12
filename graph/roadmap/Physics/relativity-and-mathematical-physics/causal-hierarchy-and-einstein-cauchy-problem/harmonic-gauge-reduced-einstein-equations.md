# Harmonic-gauge decomposition of the Ricci tensor

In any coordinates, the Ricci tensor is a diagonal quasilinear wave operator on the metric plus symmetrized derivatives of the wave-coordinate functions $\Gamma^\lambda = -\Box_g x^\lambda$, so in wave coordinates the vacuum Einstein equations are a hyperbolic system.

*Formalization note.* In the Lean, the decomposition holds in every smooth coordinate chart with smooth inverse on a smooth Lorentzian spacetime of any finite positive dimension $n+1$, without the restriction $n \ge 3$, using the curvature convention $R(X,Y)Z = \nabla_X\nabla_Y Z - \nabla_Y\nabla_X Z - \nabla_{[X,Y]}Z$. It also states that $Q_{\mu\nu} = \sum_{p,q} C(g)_{pq\mu\nu}(\partial_{p_1} g_{p_2 p_3})(\partial_{q_1} g_{q_2 q_3})$ with universal coefficients $C(g)$ smooth on the invertible matrices, that the principal symbol $g^{\alpha\beta}\xi_\alpha\xi_\beta$ has signature $(-,+,\dots,+)$ after a linear change of cotangent coordinates, and that when $\Gamma^\lambda = 0$ the vacuum equations $\operatorname{Ric}_{\mu\nu} = 0$ are equivalent to $g^{\alpha\beta}\partial_\alpha\partial_\beta g_{\mu\nu} = 2Q_{\mu\nu}$.

## Statement

Let $U \subseteq \mathbb{R}^{n+1}$ ($n \ge 3$) carry coordinates $(x^0, x^1, \dots, x^n)$ and a smooth Lorentzian metric $g$ of signature $(-, +, \dots, +)$ with Christoffel symbols $\Gamma^\lambda_{\mu\nu}$. Define the **wave-coordinate (harmonic-gauge) functions**

$$
\Gamma^\lambda = g^{\alpha\beta} \Gamma^\lambda_{\alpha\beta} = -\Box_g x^\lambda \qquad (\lambda = 0, \dots, n).
$$

In any coordinate chart, the Ricci tensor splits identically as

$$
\operatorname{Ric}_{\mu\nu}(g) = \operatorname{Ric}^{(h)}_{\mu\nu}(g) + \frac{1}{2}\!\left( g_{\mu\lambda}\partial_\nu \Gamma^\lambda + g_{\nu\lambda}\partial_\mu \Gamma^\lambda \right),
$$

where the **reduced Ricci operator** is the diagonal quasilinear wave operator

$$
\operatorname{Ric}^{(h)}_{\mu\nu}(g) = -\frac{1}{2} g^{\alpha\beta}\partial_\alpha \partial_\beta g_{\mu\nu} + Q_{\mu\nu}(g, \partial g)
$$

with quadratic first-derivative lower-order terms $Q_{\mu\nu}(g, \partial g)$.

## Expansion

Statement prerequisites:

- [Ricci curvature of a spacetime](../lorentzian-geometry-and-causal-structure/ricci.md)

## Sources

- Y. Fourès-Bruhat, "Théorème d'existence pour certains systèmes d'équations aux dérivées partielles non linéaires", *Acta Mathematica* 88 (1952), 141–225. https://doi.org/10.1007/BF02392131, §§IV–V (wave coordinates, reduced hyperbolic Einstein equations, and propagation of harmonic gauge).
- H. Ringström, *The Cauchy Problem in General Relativity*, ESI Lectures in Mathematics and Physics, European Mathematical Society, 2009. https://doi.org/10.4171/053, Chapter 14, §§14.2–14.3, Lemmas 14.3 and 14.5 (reduced Einstein equations and constraint propagation).
- Y. Choquet-Bruhat, *General Relativity and the Einstein Equations*, Oxford Mathematical Monographs, Oxford University Press, 2009. https://doi.org/10.1093/acprof:oso/9780199230723.001.0001, Chapter VI, §§6–7 (harmonic gauge and Bianchi propagation).
