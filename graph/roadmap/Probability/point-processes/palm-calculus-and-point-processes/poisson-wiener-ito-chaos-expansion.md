# Wiener–Itô chaos expansion for Poisson functionals

**Theorem (Last and Penrose, Theorem 1.3).** Let $\eta$ be a Poisson process on a measurable space $(\mathbb X,\mathcal X)$ with $\sigma$-finite intensity $\lambda$, defined on a probability space with probability measure $\mathbb P$. Let $F=f(\eta)$ be a real functional with $\mathbb E[F^2]<\infty$. For $n\ge 1$, define the symmetric kernel $f_n\in L^2(\lambda^{\otimes n})$ by

$$f_n(x_1,\ldots,x_n)=\frac{1}{n!}\mathbb E[D^n_{x_1,\ldots,x_n}f(\eta)]$$

for $\lambda^{\otimes n}$-almost every tuple, where $D^n$ is the iterated add-one difference. If $I_n$ is the order-$n$ multiple Wiener–Itô integral with respect to the compensated process $\eta-\lambda$, then

$$F=\mathbb E[F]+\sum_{n=1}^{\infty}I_n(f_n),$$

with convergence in $L^2(\mathbb P)$. In any such $L^2$ representation with a constant term and symmetric square-integrable kernels, the constant is $\mathbb E[F]$ and each kernel agrees with $f_n$ almost everywhere for its product intensity measure.

## Depends on

- [Poisson random measure with σ-finite intensity](../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)
- [Iterated add-one differences](iterated-add-one-differences.md)
- [Orthogonality of compensated Poisson multiple integrals](poisson-multiple-integral-orthogonality.md)

## Proof depends on

- [Fock space isometry for Poisson functionals](poisson-fock-space-isometry.md)

## Sources

- G. Last and M. D. Penrose, Poisson process Fock space representation, chaos expansion and covariance inequalities, Probability Theory and Related Fields 150 (2011), 663–690, §1, equation (1.3) and Theorem 1.3, equation (1.9), <https://doi.org/10.1007/s00440-010-0288-5>.
