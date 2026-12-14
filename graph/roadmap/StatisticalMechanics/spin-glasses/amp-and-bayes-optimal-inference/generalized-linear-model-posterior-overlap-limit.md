# Posterior-overlap limit for high-dimensional generalized linear models

Assume the hypotheses of the replica-symmetric free-entropy theorem, suppose that the output channel $P_{\mathrm{out}}$ is informative, and assume that the prior $P_0$ has moments of every order. Let $D^*$ be the set of measurement rates $\alpha>0$ for which the replica-symmetric variational formula has a unique optimizing overlap $q^*(\alpha)$. The complement of $D^*$ in $\mathbb R_{>0}$ is at most countable, and $q^*$ is continuous on $D^*$.

**Theorem (Barbier–Krzakala–Macris–Miolane–Zdeborová, 2019, Theorem 2).** For every $\alpha\in D^*$, if $x$ is an independent sample from the posterior $P(\,\cdot\mid Y,\Phi)$, then

$$
\left|\frac1n\sum_{i=1}^n x_iX_i^*\right|
\xrightarrow[n\to\infty]{\ \mathrm{prob.}\ }q^*(\alpha).
$$

The absolute value accounts for output channels that leave the global sign of the planted signal unidentifiable.

## Depends on

- [Replica-symmetric potential of a high-dimensional generalized linear model](generalized-linear-model-replica-symmetric-potential.md)
- [Replica-symmetric free-entropy formula for high-dimensional generalized linear models](generalized-linear-model-replica-symmetric-free-entropy.md)
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md)

## Proof depends on

- [Guo–Shamai–Verdú I-MMSE identity for Gaussian channels](i-mmse-relation-for-gaussian-channels.md): side-channel differentiation identifies overlap moments at differentiability points
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): posterior replicas have the same overlap moments as the planted signal

## Sources

- J. Barbier, F. Krzakala, N. Macris, L. Miolane, and L. Zdeborová, "Optimal errors and phase transitions in high-dimensional generalized linear models", *Proceedings of the National Academy of Sciences* 116 (2019), 5451–5460, Theorem 2; SI Appendix §2.2, Proposition 1 and Theorem 2, [doi:10.1073/pnas.1802705116](https://doi.org/10.1073/pnas.1802705116).
