# Huang–Sellke hardness above the extended Parisi threshold

Consider a mixed even spherical or Ising $p$-spin Hamiltonian with model $(\xi,h)$, and let $\operatorname{ALG}$ be its extended Parisi algorithmic threshold in the corresponding setting.

For every $\varepsilon>0$, there are constants $\lambda,c,N_0>0$, depending only on $(\xi,h,\varepsilon)$, such that for every $N\ge N_0$, every $\nu\in[0,1]$, and every $(\lambda,\nu)$ overlap-concentrated algorithm $\mathcal A_N$ with values in $B_N$ in the spherical case or $C_N$ in the Ising case,

$$
\mathbb P\!\left(
\frac1N H_N\bigl(\mathcal A_N(H_N)\bigr)
\ge \operatorname{ALG}+\varepsilon
\right)
\le
\exp(-cN)+3\left(\frac{\nu}{\lambda}\right)^c.
$$

Consequently, for every fixed $\tau,\varepsilon>0$, there are $c_\tau>0$ and $N_\tau$ depending only on $(\xi,h,\varepsilon,\tau)$ such that every algorithm that is $\tau$-Lipschitz for the normalized disorder distance and output norm attains at least $\operatorname{ALG}+\varepsilon$ with probability at most $\exp(-c_\tau N)$ for every $N\ge N_\tau$.

## Depends on

- [Mixed even p-spin Hamiltonians and correlated copies](mixed-even-p-spin-hamiltonians-and-correlated-copies.md): the optimization problem and output sets
- [Overlap-concentrated p-spin algorithms](overlap-concentrated-p-spin-algorithms.md): the algorithmic hypothesis
- [Extended Parisi algorithmic thresholds for mixed even p-spin models](extended-parisi-algorithmic-thresholds.md): the value $\operatorname{ALG}$

## Proof depends on

- [Huang–Sellke branching-OGP upper bound](huang-sellke-branching-ogp-upper-bound.md): the forbidden ultrametric constellation above $\operatorname{ALG}$
- [Lipschitz p-spin algorithms are overlap concentrated](lipschitz-algorithms-are-overlap-concentrated.md): the Lipschitz corollary

## Background

- [AMP Bayes-optimality and the spinodal hard-phase barrier](amp-bayes-optimality-and-hard-phase-barrier.md): AMP hard-phase barrier and algorithmic versus information-theoretic thresholds
- [Talagrand–Chen Parisi formula in Crisanti–Sommers form](../spherical-parisi-and-cavity-bridge/talagrand-chen-parisi-formula-in-crisanti-sommers-form.md): spherical Parisi free energy whose zero-temperature limit yields the ground-state threshold $\mathrm{OPT}(\xi)$
- [The Parisi formula for the SK model](../sherrington-kirkpatrick-model/tendsto-free-energy-parisi.md): the Ising SK Parisi benchmark
- [Joint state evolution for symmetric AMP](symmetric-amp-joint-state-evolution.md): joint empirical limits for one symmetric AMP history
- [Low-degree conjecture](../../../Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/low-degree-conjecture.md): a complementary algorithmic hardness framework
- [Low-degree threshold of the spiked Wigner model](../../../Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/spiked-wigner-low-degree-threshold.md): the low-degree threshold for spiked Wigner detection
- [Low-degree hardness of tensor principal component analysis](../../../Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/tensor-pca-low-degree-hardness.md): the low-degree hardness gap for spiked tensor PCA

## Expansion

Break into the proof of Theorem 5 in the source: (1) for the algorithm’s overlap correlation function $\chi$, first treat $\chi(0)=1$ separately, when the output is almost surely a fixed vector of normalized norm one; otherwise use Proposition 3.1 to check the hypotheses of the branching bound; (2) Lemma 3.4 and Proposition 3.6(c), extending a tree of relaxed outputs to the sphere or cube under the regularity event from Proposition 2.3, using Subag 2021, Remark 6 in the spherical case and Sellke 2021, including Lemma 2.6, in the Ising case; (3) Proposition 3.8, the Borell–TIS concentration bound for the constrained grand Hamiltonian; and (4) Proposition 3.6 and the completion of Theorem 5 in §3.4.

## Sources

- B. Huang and M. Sellke, "Tight Lipschitz hardness for optimizing mean field spin glasses", arXiv:2110.07847v2, Theorem 3, Theorem 5, Remark 2.1, and §§3.3–3.6, pp. 5, 12, and 17–24, [arXiv:2110.07847](https://arxiv.org/abs/2110.07847); published in *Communications on Pure and Applied Mathematics* 78 (2025), 60–119, [doi:10.1002/cpa.22222](https://doi.org/10.1002/cpa.22222).
