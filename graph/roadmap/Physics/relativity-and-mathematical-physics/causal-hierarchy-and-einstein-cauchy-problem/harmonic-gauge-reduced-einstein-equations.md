# Harmonic-gauge decomposition of the Ricci tensor

In any smooth coordinates with smooth inverse on a smooth Lorentzian spacetime without boundary of finite positive dimension \(n+1\), equipped with its smooth torsion-free metric-compatible connection and time orientation, the Ricci tensor is a diagonal quasilinear wave operator on the metric plus symmetrized derivatives of the wave-coordinate functions \(\Gamma^\lambda = -\Box_g x^\lambda\), so in wave coordinates the vacuum Einstein equations are a hyperbolic system.

More precisely, let \(U\) be the open coordinate domain, let \(g_{ij}\) be the smooth invertible metric-component matrix on \(U\), let \(g^{ab}\) be its inverse, and set
\[
\Gamma^k_{ij}=\frac12 g^{k\ell}
(\partial_i g_{j\ell}+\partial_j g_{i\ell}-\partial_\ell g_{ij}),
\qquad
\Gamma^k=g^{ab}\Gamma^k_{ab},
\qquad
\Box_g f=g^{ab}(\partial_a\partial_b f-\Gamma^k_{ab}\partial_k f).
\]
Using the curvature convention \(R(X,Y)Z=\nabla_X\nabla_YZ-\nabla_Y\nabla_XZ-\nabla_{[X,Y]}Z\), throughout \(U\),
\[
\operatorname{Ric}_{ij}
=-\frac12 g^{ab}\partial_a\partial_b g_{ij}
+\frac12(g_{ik}\partial_j\Gamma^k+g_{jk}\partial_i\Gamma^k)
+Q_{ij}(g,\partial g).
\]
There are universal coefficients \(C(g)\), independent of the spacetime and chart and smooth on the invertible matrices, such that
\[
Q_{ij}(g,\partial g)
=\sum_{p,q}C(g)_{pqij}
(\partial_{p_1}g_{p_2p_3})(\partial_{q_1}g_{q_2q_3}),
\]
where \(p,q\) range over triples of coordinate indices. Thus the remainder depends only on the metric and is homogeneous quadratic in its first derivatives.

The common diagonal principal symbol \(g^{ab}\xi_a\xi_b\) has Lorentzian signature: at every point of \(U\), an invertible linear change \(\eta=L\xi\) gives
\[
g^{ab}\xi_a\xi_b=-\eta_0^2+\sum_{i=1}^{n}\eta_i^2.
\]
If \(\Gamma^k=0\) throughout \(U\), the vacuum equations \(\operatorname{Ric}_{ij}=0\) throughout \(U\) are equivalent to the diagonal quasilinear hyperbolic system
\[
g^{ab}\partial_a\partial_b g_{ij}=2Q_{ij}(g,\partial g)
\]
throughout \(U\), for every pair of coordinate indices.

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
