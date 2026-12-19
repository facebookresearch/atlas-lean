# Poincare inequality for Poisson functionals

The variance of a square-integrable Poisson functional is bounded by the expected squared add-one cost, with equality only for linear functionals.

**Theorem (Poincaré inequality for Poisson functionals).** Let $\eta$ be a Poisson process on a measurable space $(\mathbb X,\mathcal X)$ with $\sigma$-finite intensity measure $\lambda$, and let $F=f(\eta)$ with $\mathbb E F^2<\infty$. Define the difference operator $D_xF=f(\eta+\delta_x)-f(\eta)$ for $x\in\mathbb X$. Then

$$\operatorname{Var}F\le\mathbb E\int_{\mathbb X}(D_xF)^2\,\lambda(dx),$$

with equality if and only if $F=\mathbb E F+\int g\,d(\eta-\lambda)$ for some $g\in L^2(\lambda)$ (that is, $F-\mathbb EF$ belongs to the first Wiener–Itô chaos).

## Expansion

Define iterated difference operators and prove the Fock space representation E[F^2] = sum over n >= 0 of (1/n!) times the squared L^2(lambda^n) norm of E[D^n F]. Deduce the chaos expansion F = E F + sum over n >= 1 of I_n(f_n) with f_n = (1/n!) E[D^n F] and orthogonal chaoses of variance n! ||f_n||^2. Then Var F = sum over n >= 1 of n! ||f_n||^2, while E integral of (D_x F)^2 lambda(dx) = sum over n >= 1 of n times n! ||f_n||^2, because D_x I_n(f_n) = n I_{n-1}(f_n(x, .)). Since n >= 1 for every term, the inequality follows, with equality exactly when f_n = 0 for all n >= 2, that is, when F - E F lies in the first chaos.

## Depends on

- [Poisson random measure with σ-finite intensity](../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)

## Proof depends on

- [Mecke equation](../poisson-point-processes/lintegral-lintegral-mecke.md)
- [Slivnyak's theorem on Palm distributions of Poisson processes](slivnyak-palm-distribution-of-poisson-process.md)

## Sources

- G. Last and M. D. Penrose, Poisson process Fock space representation, chaos expansion and covariance inequalities, Probability Theory and Related Fields 150 (2011), 663-690, <https://doi.org/10.1007/s00440-010-0288-5>.
- G. Last and M. Penrose, Lectures on the Poisson Process, Cambridge University Press (2017), Chapter 18, <https://doi.org/10.1017/9781316104477>.
