# Replica-symmetric mutual-information limit for rank-one matrix estimation

For any finite-second-moment scalar prior, the mutual information per coordinate in symmetric rank-one Gaussian matrix estimation converges to the minimum of a one-dimensional replica-symmetric potential.

Let $P_X$ be a probability distribution on $\mathbb R$ with second moment $\rho:=\mathbb E[X^2]<\infty$. Let $X_1^*,\ldots,X_n^*$ be i.i.d. with law $P_X$ and, for $\lambda>0$, observe

$$
Y_{ij}=\sqrt{\frac\lambda n}\,X_i^*X_j^*+Z_{ij},
\qquad 1\le i<j\le n,
$$

where the $Z_{ij}$ are independent standard Gaussians. For $\gamma\ge0$, write

$$
I_{P_X}(\gamma):=I\!\left(X;\sqrt\gamma\,X+\widetilde Z\right)
$$

for the scalar Gaussian-channel mutual information, with $X\sim P_X$ and $\widetilde Z\sim\mathcal N(0,1)$ independent, and define

$$
i_{\mathrm{RS}}(q;\lambda)
 :=\frac\lambda4(\rho-q)^2+I_{P_X}(\lambda q),
\qquad 0\le q\le\rho.
$$

**Theorem (Lelarge–Miolane, Theorem 1).** For every $\lambda>0$,

$$
\lim_{n\to\infty}\frac1n I(X^*;Y)
=\min_{q\in[0,\rho]}i_{\mathrm{RS}}(q;\lambda).
$$

## Depends on

- [Spiked Wigner model and the BBP spectral phase transition](spiked-wigner-model-and-bbp-spectral-transition.md): the symmetric rank-one Gaussian observation model
- [Guo–Shamai–Verdú I-MMSE identity for Gaussian channels](i-mmse-relation-for-gaussian-channels.md): the scalar Gaussian-channel mutual information in the potential
- [Replica-symmetric free-energy formula for bounded rank-one priors](bounded-prior-rank-one-free-energy-replica-formula.md): the adaptive-interpolation formula for bounded priors

## Proof depends on

- [Replica-symmetric free-energy formula for bounded rank-one priors](bounded-prior-rank-one-free-energy-replica-formula.md): the bounded-support formula in free-energy variables
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): posterior identities used by the rank-one free-energy proof

## Idea

Barbier–Macris prove the bounded-prior free-energy formula, while Lelarge–Miolane express the corresponding mutual-information limit directly in the off-diagonal observation convention. For a general finite-second-moment prior, truncate and quantize the prior, compare the finite-size free energies and scalar potentials uniformly, and then remove the approximation.

## Sources

- M. Lelarge and L. Miolane, "Fundamental limits of symmetric low-rank matrix estimation", *Probability Theory and Related Fields* 173 (2019), 859–929, Theorem 1 and §6.2.2; numbering and passages checked in [arXiv:1611.03888v3](https://arxiv.org/abs/1611.03888v3), [doi:10.1007/s00440-018-0845-x](https://doi.org/10.1007/s00440-018-0845-x).
- J. Barbier and N. Macris, "The adaptive interpolation method: a simple scheme to prove replica formulas in Bayesian inference", *Probability Theory and Related Fields* 174 (2019), 1133–1185, Theorem 1 and Remark 1; numbering and passages checked in [arXiv:1705.02780v6](https://arxiv.org/abs/1705.02780v6), [doi:10.1007/s00440-018-0879-0](https://doi.org/10.1007/s00440-018-0879-0).
