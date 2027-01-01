# Adaptive trial parameters match the step-starting overlaps

The discrete rank-one adaptive interpolation admits a recursive choice of nonnegative, nondecreasing trial parameters equal to the posterior mean overlap at the start of each local step.

For fixed dimension $n$ and number of steps $K$, use the perturbed discrete Barbier–Macris interpolation with a prior supported on $[-M,M]$. At step $k$, let $\langle\cdot\rangle_{k,0;\varepsilon}$ be the Gibbs average at local time $t=0$.

**Lemma (Barbier–Macris, 2019, Lemma 4).** The trial parameters can be selected recursively as

$$
m_k(\varepsilon):=\mathbb E\langle Q_n\rangle_{k,0;\varepsilon},
\qquad k=1,\ldots,K.
$$

Each $m_k$ is nonnegative, differentiable, and nondecreasing in $\varepsilon$, and bounded by $M^2$. The choice is well-defined because the $(k,0)$ interpolating system depends only on $m_1,\ldots,m_{k-1}$.

## Depends on

- [Discrete adaptive interpolation for rank-one matrix estimation](discrete-adaptive-interpolation-for-rank-one-matrix-estimation.md): at $t=0$, triangular dependence of the $k$th step on the preceding trial parameters
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): nonnegativity and derivative identities for posterior overlaps

## Proof depends on

- [Discrete adaptive interpolation for rank-one matrix estimation](discrete-adaptive-interpolation-for-rank-one-matrix-estimation.md): at $t=0$ the first step contains no trial parameter and step $k$ uses only the preceding ones
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): expresses the $\varepsilon$ derivative as an expected variance

## Sources

- J. Barbier and N. Macris, "The adaptive interpolation method: a simple scheme to prove replica formulas in Bayesian inference", *Probability Theory and Related Fields* 174 (2019), 1133–1185, Lemmas 3–4, equations (43)–(44), and §2.6; numbering and passages checked in [arXiv:1705.02780v6](https://arxiv.org/abs/1705.02780v6), [doi:10.1007/s00440-018-0879-0](https://doi.org/10.1007/s00440-018-0879-0).
