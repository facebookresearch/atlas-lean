# Conjugate points on a complete generic causal geodesic

Let $(M,g)$ be a connected, Hausdorff, second-countable smooth spacetime without boundary, of dimension four and signature $(-,+,+,+)$. Let $\gamma:I\to M$ be an affinely parametrized causal geodesic on an interval $I$. At each $t\in I$ write $V=\dot\gamma(t)$ and $V^\perp=\{X\in T_{\gamma(t)}M:g(X,V)=0\}$.

For a timelike geodesic use the space $Q_t=V^\perp$; for a null geodesic use $Q_t=V^\perp/\mathbb R V$. With $R$ the curvature tensor in the [Ricci convention](../lorentzian-geometry-and-causal-structure/ricci.md), the tidal operator on this space is

$$
\mathcal R_t:Q_t\to Q_t,\qquad [X]\longmapsto [R(X,V)V],
$$

where brackets do nothing in the timelike case. The **generic condition** along a geodesic is that $\mathcal R_t\ne 0$ for at least one parameter in its domain.

**Proposition.** Suppose $\gamma$ is complete, with $I=\mathbb R$. If the generic condition holds along $\gamma$ and $\operatorname{Ric}(\dot\gamma(t),\dot\gamma(t))\ge 0$ for every $t\in\mathbb R$, then there are $a<b$ conjugate along $\gamma$. Neither parameter is prescribed.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Causal vectors](../lorentzian-geometry-and-causal-structure/is-causal.md)
- [Geodesic velocity curves](../lorentzian-geometry-and-causal-structure/is-geodesic-velocity-curve-on.md)
- [Ricci curvature of a spacetime](../lorentzian-geometry-and-causal-structure/ricci.md)
- [Conjugate parameters and the Jacobi equation](loss-of-maximality-beyond-a-conjugate-point.md)

## Proof depends on

- [Raychaudhuri inequality along a matrix Jacobi solution](../../../Analysis/ordinary-differential-equations/matrix-jacobi-equations/raychaudhuri-le-of-mem.md) (two-dimensional null screen)
- [Focal point of a matrix Jacobi equation](../../../Analysis/ordinary-differential-equations/matrix-jacobi-equations/exists-det-eq-zero.md) (negative expansion on that screen)

## Sources

- R. Steinbauer, [*The singularity theorems of General Relativity and their low regularity extensions*](https://arxiv.org/abs/2206.05939v2), *Jahresbericht der Deutschen Mathematiker-Vereinigung* 125(2) (2023), 73–119; arXiv:2206.05939v2 (listing read 2026-12-19: final invited review, DOI 10.1365/s13291-022-00263-7), §§2.1–2.2, §3.2, (3.1), (3.3)–(3.7), and §3.5, (GC), Proposition 3.12 and (3.14).
- S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge University Press (1973), Propositions 4.4.2 and 4.4.5 (not read; unverified).
