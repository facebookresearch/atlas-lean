# Averaged overlap concentration along adaptive interpolation

For a bounded prior, adding a vanishing scalar side channel forces the signal–replica overlap to concentrate after averaging over the side-channel strength and the discrete adaptive-interpolation path.

Use the perturbed discrete rank-one matrix interpolation with a prior $P_0$ supported on $[-M,M]$ and signal–replica overlap

$$
Q_n:=\frac1n\sum_{i=1}^nX_iS_i.
$$

Let $K_n\to\infty$, let $0<a_n<b_n<1$, and for $k=1,\ldots,K_n$ let the trial parameter $m_k^{(n)}(\varepsilon)\in[0,M^2]$ be differentiable and nondecreasing in $\varepsilon$.

**Lemma (Barbier–Macris, 2019, Lemma 2).** For every $0<\alpha<1/4$ there is a constant $C>0$, depending on $M$ and $\mathbb E[S^2]$ but independent of $n,K_n,b_n$ and the set of trial parameters, such that

$$
\int_{a_n}^{b_n}\frac1{K_n}\sum_{k=1}^{K_n}\int_0^1
\mathbb E\!\left\langle
\left(Q_n-\mathbb E\langle Q_n\rangle_{k,t;\varepsilon}\right)^2
\right\rangle_{k,t;\varepsilon}\,dt\,d\varepsilon
\le \frac{C}{a_n^2n^\alpha}.
$$

In particular, taking $b_n=2a_n$ and letting $a_n\downarrow0$ slowly enough makes the averaged overlap fluctuation vanish.

## Depends on

- [Discrete adaptive interpolation for rank-one matrix estimation](discrete-adaptive-interpolation-for-rank-one-matrix-estimation.md): the perturbed Gibbs measures and overlap
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): signal–replica and replica–replica moment identities
- [Concentration of the interpolating free energy for rank-one estimation](rank-one-interpolating-free-energy-concentration.md): concentration with respect to the quenched disorder

## Proof depends on

- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): identifies side-channel derivatives with overlap moments
- [Concentration of the interpolating free energy for rank-one estimation](rank-one-interpolating-free-energy-concentration.md): controls quenched fluctuations of the derivative observable

## Idea

The side-channel derivative of the free energy is a scalar observable whose thermal fluctuations are controlled by concavity. Concentration of the random free energy controls the remaining quenched fluctuations. Nishimori identities convert the resulting bound into the displayed variance of $Q_n$.

## Sources

- J. Barbier and N. Macris, "The adaptive interpolation method: a simple scheme to prove replica formulas in Bayesian inference", *Probability Theory and Related Fields* 174 (2019), 1133–1185, Lemma 2 and §§5–7; numbering and passages checked in [arXiv:1705.02780v6](https://arxiv.org/abs/1705.02780v6), [doi:10.1007/s00440-018-0879-0](https://doi.org/10.1007/s00440-018-0879-0).
