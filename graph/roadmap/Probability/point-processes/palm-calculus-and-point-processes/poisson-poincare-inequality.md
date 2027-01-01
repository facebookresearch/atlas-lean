# Poincare inequality for Poisson functionals

The variance of a square-integrable Poisson functional is bounded by the expected squared add-one cost, with equality only for linear functionals.

**Theorem (Poincaré inequality for Poisson functionals).** Let $\eta$ be a Poisson process on a measurable space $(\mathbb X,\mathcal X)$ with $\sigma$-finite intensity measure $\lambda$, and let $F=f(\eta)$ with $\mathbb E F^2<\infty$. Define the difference operator $D_xF=f(\eta+\delta_x)-f(\eta)$ for $x\in\mathbb X$. Then

$$\operatorname{Var}F\le\mathbb E\int_{\mathbb X}(D_xF)^2\,\lambda(dx),$$

with equality if and only if $F=\mathbb E F+\int g\,d(\eta-\lambda)$ for some $g\in L^2(\lambda)$ (that is, $F-\mathbb EF$ belongs to the first Wiener–Itô chaos).

## Expansion


The iterated add-one differences define the kernels in the Fock space isometry and in the Wiener–Itô chaos expansion. Orthogonality of the multiple integrals expresses the variance as the sum of the squared norms of the nonconstant chaos components. For symmetric kernels, prove $D_x I_n(f_n)=n I_{n-1}(f_n(x,\cdot))$ almost everywhere for $n\ge1$. Then justify the passage from finite chaos sums to arbitrary square-integrable Poisson functionals, including when the add-one energy is infinite. The resulting energy identity weights the variance contribution of order $n$ by $n$; comparing the two series gives the inequality and leaves only the first chaos in the equality case.

## Depends on

- [Poisson random measure with σ-finite intensity](../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)

## Proof depends on

- [Mecke equation](../poisson-point-processes/lintegral-lintegral-mecke.md)
- [Slivnyak's theorem on Palm distributions of Poisson processes](slivnyak-palm-distribution-of-poisson-process.md)
- [Fock space isometry for Poisson functionals](poisson-fock-space-isometry.md)
- [Orthogonality of compensated Poisson multiple integrals](poisson-multiple-integral-orthogonality.md)
- [Wiener–Itô chaos expansion for Poisson functionals](poisson-wiener-ito-chaos-expansion.md)

## Sources

- G. Last and M. D. Penrose, Poisson process Fock space representation, chaos expansion and covariance inequalities, Probability Theory and Related Fields 150 (2011), 663-690, <https://doi.org/10.1007/s00440-010-0288-5>.
- G. Last and M. Penrose, Lectures on the Poisson Process, Cambridge University Press (2017), Chapter 18, <https://doi.org/10.1017/9781316104477>.
