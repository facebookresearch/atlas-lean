# Bayes-optimal matrix MMSE in high-dimensional generalized linear models

Under the hypotheses of the posterior-overlap theorem, let $q^*(\alpha)$ be the unique optimizing overlap at a measurement rate $\alpha\in D^*$. The Bayes estimator of the sign-invariant rank-one matrix $X^*(X^*)^\top$ is its posterior mean $\mathbb E[X^*(X^*)^\top\mid Y,\Phi]$.

**Theorem (Barbier–Krzakala–Macris–Miolane–Zdeborová, 2019, Theorem 2).** The normalized Bayes-optimal matrix minimum mean-square error satisfies

$$
\lim_{n\to\infty}\frac1{n^2}\,
\mathbb E\left[
\left\|X^*(X^*)^\top-
\mathbb E\!\left[X^*(X^*)^\top\mid Y,\Phi\right]
\right\|_F^2
\right]
=\rho^2-q^*(\alpha)^2.
$$

This error remains informative for channels that cannot distinguish $X^*$ from $-X^*$.

## Depends on

- [Posterior-overlap limit for high-dimensional generalized linear models](generalized-linear-model-posterior-overlap-limit.md)
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md)

## Proof depends on

- [Posterior-overlap limit for high-dimensional generalized linear models](generalized-linear-model-posterior-overlap-limit.md): convergence of the squared posterior overlap to $q^*(\alpha)^2$
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): the posterior second moment of $X^*(X^*)^\top$ is expressed through two posterior replicas

## Sources

- J. Barbier, F. Krzakala, N. Macris, L. Miolane, and L. Zdeborová, "Optimal errors and phase transitions in high-dimensional generalized linear models", *Proceedings of the National Academy of Sciences* 116 (2019), 5451–5460, Theorem 2 and equation (13); SI Appendix §2.2, Corollary 4 and equation (55), [doi:10.1073/pnas.1802705116](https://doi.org/10.1073/pnas.1802705116).
