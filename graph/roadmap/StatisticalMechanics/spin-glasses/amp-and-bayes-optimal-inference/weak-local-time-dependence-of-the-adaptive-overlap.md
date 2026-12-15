# Weak local-time dependence of the adaptive overlap

Within one discrete interpolation step, the expected signal–replica overlap changes by at most order $n/K$ as the local interpolation time varies.

Use the discrete Barbier–Macris interpolation with fixed $K$, side-channel strength $\varepsilon$, and trial parameters in one fixed bounded set: $0\le m_k\le B<\infty$.

$$
Q_n:=\frac1n\sum_{i=1}^nX_iS_i.
$$

**Lemma (Barbier–Macris, 2019, Lemma 3).** If the prior has finite fourth moment, then for every $k\in\{1,\ldots,K\}$ and $t\in[0,1]$,

$$
\mathbb E\langle Q_n\rangle_{k,t;\varepsilon}
 -\mathbb E\langle Q_n\rangle_{k,0;\varepsilon}
 =O\!\left(\frac nK\right).
$$

The bound is uniform in $\varepsilon$ and in trial parameters satisfying the fixed bound $B$. It remains valid for sequences $K=K_n$ and bounded $m_k=m_k^{(n)}(\varepsilon)$.

## Depends on

- [Discrete adaptive interpolation for rank-one matrix estimation](discrete-adaptive-interpolation-for-rank-one-matrix-estimation.md): the $(k,t)$ Gibbs measures and overlap
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): posterior moment identities used in the comparison

## Proof depends on

- [Stein's lemma](../../../Probability/statistical-estimation/stein-s-lemma-and-james-stein-estimation/integrable-and-integral-sub-mul-gaussian.md): Gaussian integration by parts in the local-time derivative
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): replaces planted-signal factors by replica factors

## Idea

Differentiate the expected overlap with respect to the local time. Gaussian integration by parts and Nishimori reduce the derivative to bounded posterior moments; integrating from $0$ to $t$ gives the $n/K$ estimate.

## Sources

- J. Barbier and N. Macris, "The adaptive interpolation method: a simple scheme to prove replica formulas in Bayesian inference", *Probability Theory and Related Fields* 174 (2019), 1133–1185, Lemma 3, equation (42), and Appendix B; numbering and passages checked in [arXiv:1705.02780v6](https://arxiv.org/abs/1705.02780v6), [doi:10.1007/s00440-018-0879-0](https://doi.org/10.1007/s00440-018-0879-0).
