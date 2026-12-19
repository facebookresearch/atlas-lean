# Fock space isometry for Poisson functionals

**Theorem (Last and Penrose, Theorem 1.1).** Let $\eta$ be a Poisson process on a measurable space $(\mathbb X,\mathcal X)$ with $\sigma$-finite intensity $\lambda$, and let $P_\eta$ be its law on the space of counting measures. For $f\in L^2(P_\eta)$ and $n\ge 1$, set $T_nf(x_1,\ldots,x_n)=\mathbb E[D^n_{x_1,\ldots,x_n}f(\eta)]$, where $D^n$ is the iterated add-one difference. These expectations are defined for $\lambda^{\otimes n}$-almost every tuple, and $T_nf$ is a symmetric member of $L^2(\lambda^{\otimes n})$. For all real $f,h\in L^2(P_\eta)$,

$$\mathbb E[f(\eta)h(\eta)]=\mathbb E[f(\eta)]\,\mathbb E[h(\eta)]+\sum_{n=1}^{\infty}\frac{1}{n!}\int_{\mathbb X^n}(T_nf)(T_nh)\,d\lambda^{\otimes n}.$$

## Depends on

- [Poisson random measure with σ-finite intensity](../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)
- [Iterated add-one differences](iterated-add-one-differences.md)

## Proof depends on

- [Mecke equation](../poisson-point-processes/lintegral-lintegral-mecke.md)

## Sources

- G. Last and M. D. Penrose, Poisson process Fock space representation, chaos expansion and covariance inequalities, Probability Theory and Related Fields 150 (2011), 663–690, §1, equation (1.3) and Theorem 1.1, equations (1.4)–(1.5); §2, Lemma 2.3 and proof of Theorem 1.1, <https://doi.org/10.1007/s00440-010-0288-5>.
