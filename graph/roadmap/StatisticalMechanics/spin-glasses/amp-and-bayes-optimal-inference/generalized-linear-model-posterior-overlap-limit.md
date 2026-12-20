# Posterior-overlap limit for high-dimensional generalized linear models

Assume the hypotheses of the replica-symmetric free-entropy theorem, suppose that $P_{\mathrm{out}}$ is informative, assume that $P_0$ has moments of every order, and let $\alpha\in D^*$ with unique optimizing overlap $q^*(\alpha)$.

**Theorem (Barbier–Krzakala–Macris–Miolane–Zdeborová, 2019, Theorem 2).** If $x$ is an independent sample from the posterior $P(\,\cdot\mid Y,\Phi)$, then

$$
\left|\frac1n\sum_{i=1}^n x_iX_i^*\right|
\xrightarrow[n\to\infty]{\ \mathrm{prob.}\ }q^*(\alpha).
$$

The absolute value accounts for output channels that leave the global sign of the planted signal unidentifiable.

## Depends on

- [Uniqueness of the generalized-linear-model overlap optimizer except at countably many rates](generalized-linear-model-overlap-optimizer-uniqueness.md)

## Proof depends on

- [Guo–Shamai–Verdú I-MMSE identity for Gaussian channels](i-mmse-relation-for-gaussian-channels.md): side-channel differentiation gives the upper overlap bound
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): posterior replicas have the same overlap moments as the planted signal

## Expansion

Complete the lower-bound route used by SI Theorem 2: separate the perturbed-model mutual information and moment bounds (SI Propositions 9–11), the generalized optimal generalization-error theorem (SI Theorem 4), and the strict separation supplied by informative channels (SI Propositions 23–24); then record the Prokhorov compactness, Portmanteau convergence and Lindeberg replacement steps used to identify every subsequential limit.

## Sources

- J. Barbier, F. Krzakala, N. Macris, L. Miolane, and L. Zdeborová, "Optimal errors and phase transitions in high-dimensional generalized linear models", *Proceedings of the National Academy of Sciences* 116 (2019), 5451–5460, Theorem 2; SI Appendix §2.2, Theorem 2, and §5.3, [doi:10.1073/pnas.1802705116](https://doi.org/10.1073/pnas.1802705116).
