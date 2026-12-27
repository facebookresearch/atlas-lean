# Moving a clamped test function into the Monge–Ampère bracket

Let $\omega\subset\mathbb R^2$ be a bounded simply connected Lipschitz domain and $u,v,z\in H^2_0(\omega)$ real. For the Sobolev Monge–Ampère bracket,

$$
\int_\omega [u,v]z\,dx
=\int_\omega [z,v]u\,dx
=-\int_\omega \bigl(\operatorname{cof}(D^2z)\nabla u\bigr)\cdot\nabla v\,dx.
$$

Here $D^2$ and $\nabla$ denote the weak Hessian and gradient. With $z_{ij}=\partial_{ij}z$ in Cartesian coordinates, the cofactor matrix in the last integral is

$$
\operatorname{cof}(D^2z)=
\begin{pmatrix}z_{22}&-z_{12}\\-z_{12}&z_{11}\end{pmatrix}.
$$

## Depends on

- [Monge–Ampère bracket of Sobolev plate fields](sobolev-monge-ampere-bracket.md)
- [Cofactor matrix of the Airy potential](monge-ampere-bracket-and-airy-stress-function.md)

## Proof depends on

- [Divergence of the smooth Airy stress](monge-ampere-bracket-and-airy-stress-function.md)
- [Integration identity for the formal transpose](../../../../Analysis/distributions/distributional-derivatives/integration-identity-for-the-formal-transpose.md)
- [Approximation by compactly supported smooth functions](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Zero-boundary Sobolev embedding for $n=p=2$ and $q=4$](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/rellich-kondrachov-compactness-on-domains.md)
- [Sobolev embedding into continuous functions](../../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/higher-dimensional-finite-element-methods/lagrange-elements-and-bramble-hilbert/sobolev-embedding-into-continuous-functions-on-lipschitz-domains.md)
- [Hölder's inequality for integrals](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)

## Sources

- E. Fabbrini, A. A. León Baldelli and P. Cesana, Applied Mathematical Modelling 148 (2025), 116234, [arXiv:2501.15959v1, §1.2, p. 3](https://arxiv.org/pdf/2501.15959v1#page=3) and [Appendix A.3, Lemma A.3, (A.12)–(A.16), p. 20](https://arxiv.org/pdf/2501.15959v1#page=20). This is the case of three clamped arguments; the lemma only requires $z$ to be clamped.
