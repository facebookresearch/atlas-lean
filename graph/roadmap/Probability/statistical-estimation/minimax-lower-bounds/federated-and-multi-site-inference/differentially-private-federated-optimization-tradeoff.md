# Differentially private federated optimization on heterogeneous data (DP-FedAvg vs DP-SCAFFOLD)

In differentially private federated learning across $M$ heterogeneous sites holding $R_{\mathrm{loc}}$ records each with user subsampling ratio $l$ and local data subsampling ratio $s$, DP-SCAFFOLD-warm attains the same $(\varepsilon, \delta)$-DP privacy guarantee as DP-FedAvg while eliminating the inter-site gradient-dissimilarity terms from the convex excess-risk upper bound.

Let $M \ge 1$ users each hold a local dataset $D_i$ of size $R_{\mathrm{loc}} \ge 1$ defining a convex, $\nu$-smooth local objective $F_i(w) = \frac{1}{R_{\mathrm{loc}}} \sum_{j=1}^{R_{\mathrm{loc}}} f_i(w, d_{ij})$ ($w \in \mathbb{R}^d$), with global objective $F(w) = \frac{1}{M} \sum_{i=1}^M F_i(w)$, minimizer $w^*$, and initial distance $D_0 = \|w^{(0)} - w^*\|_2$. Assume conditionally unbiased local stochastic gradients with variance at most $\varsigma^2$ and uniformly bounded per-sample gradients $\|\nabla f_i(w, d_{ij})\|_2 \le C$ (consistent with convex Lipschitz smooth losses, ensuring gradient clipping at threshold $C$ introduces no bias). Over $T$ communication rounds with user sampling ratio $l \in (0, 1]$ ($l M$ active users per round), local data sampling ratio $s = o(1)$, and $K$ local steps per round, each active user perturbs its minibatch gradient with Gaussian noise calibrated to $\ell_2$-sensitivity $S_{\mathrm{sens}} = 2 C / (s R_{\mathrm{loc}})$ and noise multiplier $\sigma_g$.

1. **Third-party and server privacy guarantee (Noble, Bellet, and Dieuleveut 2022, Theorem 4.1).** Under Assumption 1 of the paper ($s = o(1)$, $\varepsilon < 1$, and $\sigma_g = \Omega(s \sqrt{K / \log(2 T l / \delta)})$, the high-privacy regime) and $\delta > 0$, setting

$$
\sigma_g = \Omega\!\left(\frac{s \sqrt{l T K \log(2 T l / \delta) \log(2 / \delta)}}{\varepsilon \sqrt{M}}\right)
$$

guarantees that both DP-FedAvg and DP-SCAFFOLD(-warm) satisfy $(O(\varepsilon), \delta)$-DP towards any third party observing the iterates, and $(O(\varepsilon \sqrt{M / l}), \delta_s)$-DP with $\delta_s = \frac{\delta}{2}\left(\frac{1}{l} + 1\right)$ towards an honest-but-curious server (with user-level privacy obtained by replacing $S_{\mathrm{sens}} = 2 C / (s R_{\mathrm{loc}})$ with $2 C / s$).

2. **Convex utility separation (Theorem 4.2).** With $\sigma_g$ set to Theorem 4.1's level and optimally tuned $(\eta_g, \eta_l)$ and iterate weights $(w_t)_{t=1}^T$:
   - **DP-SCAFFOLD-warm** (with no gradient-dissimilarity assumption) achieves

$$
\mathbb{E}\bigl[F(\bar{w}^{(T)})\bigr] - F(w^*) = O\!\left(\frac{D_0 C \sqrt{d \log(T l / \delta) \log(1 / \delta)}}{\varepsilon M R_{\mathrm{loc}}} + \frac{\varsigma D_0}{\sqrt{s R_{\mathrm{loc}} l M K T}} + \frac{\nu D_0^2}{l^{2/3} T}\right);
$$

   - **DP-FedAvg** (under $(G, B)$-bounded gradient dissimilarity) incurs the same privacy term plus the terms $O(\varsigma D_0 / \sqrt{s R_{\mathrm{loc}} l M K T} + B^2 \nu D_0^2 / T + G D_0 \sqrt{1 - l} / \sqrt{l M T} + D_0^{4/3} \nu^{1/3} G^{2/3} / T^{2/3})$.

## Depends on

- [Differential privacy](../../../../ComputerScience/cryptography/differential-privacy/differentially-private.md)
- [Neighbouring row databases](../../../../ComputerScience/cryptography/differential-privacy/hamming-adj.md)
- [Multivariate normal distribution](../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md)
- [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md)
- [SCAFFOLD control-variate federated optimization algorithm](scaffold-control-variate-algorithm.md)
- [Differentially private stochastic gradient descent](../../../../ComputerScience/cryptography/privacy-accounting-lower-bounds-and-private-learning/private-convex-optimization-and-noisy-sgd/dp-sgd.md)
- [The Gaussian mechanism](../../../../ComputerScience/cryptography/differential-privacy/gaussian-mechanism-differentially-privat.md)
- [Tight privacy amplification by subsampling](../../../../ComputerScience/cryptography/privacy-accounting-lower-bounds-and-private-learning/shuffle-model-and-privacy-amplification/privacy-amplification-by-subsampling.md)
- [Bounded gradient dissimilarity across clients](bounded-federated-gradient-dissimilarity.md)

## Proof depends on

- [Rényi differential privacy](../../../../ComputerScience/cryptography/differential-privacy/renyi-differentially-private.md)
- [Std Gaussian map const add smul](../../../distributions/continuous/gaussian-and-log-normal-laws/translates-and-affine-images-of-the-standard-gau/std-gaussian-map-const-add-smul.md)
- [Sums of independent multivariate Gaussian vectors](../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/map-sum-multivariate-gaussian-of-i-indep.md)
- [Post-processing by a measurable map](../../../../ComputerScience/cryptography/differential-privacy/map.md)
- [SCAFFOLD control-variate federated optimization algorithm](scaffold-control-variate-algorithm.md)
- [Differentially private stochastic gradient descent](../../../../ComputerScience/cryptography/privacy-accounting-lower-bounds-and-private-learning/private-convex-optimization-and-noisy-sgd/dp-sgd.md)
- [Tight privacy amplification by subsampling](../../../../ComputerScience/cryptography/privacy-accounting-lower-bounds-and-private-learning/shuffle-model-and-privacy-amplification/privacy-amplification-by-subsampling.md)
- [Rényi privacy of a client's adaptive local releases](local-subsampled-renyi-composition.md)
- [Conditional moments of a Gaussian-perturbed minibatch gradient](noisy-local-gradient-moments.md)
- [Control lag in warm-started SCAFFOLD](warm-scaffold-control-lag.md)

## Expansion

1. **Combined privacy accounting (Theorem 4.1 and Appendix B).**
    - The one-step Rényi privacy bound at local sampling ratio $s$, including the admissible orders.
    - The sensitivity of the averaged query and the conditional law of the fresh noise averaged over $lM$ users, including the $1/\sqrt{lM}$ factor in its standard deviation.
    - Per-round Rényi and approximate DP bounds for the aggregate, and the privacy bound for the released iterates after user sampling at ratio $l$.
    - The separate privacy bound for the server's view of the selected users and their individual contributions.
    - The calibration of $\sigma_g$ over $T$ adaptive rounds for each observer, at both record and user level.
2. **Convex DP-SCAFFOLD-warm convergence (Theorem 4.2 and Appendix C).** Bounds on the server update, control lag and local drift, the warm-started Lyapunov recursion, and the weighted excess-risk bound with explicit step sizes and iterate weights.
3. **DP-FedAvg comparison and extensions (Theorem 4.2 and Appendix C).** Separate bounds for the contributions of user sampling and client drift to convex excess risk, including the full-participation case $l=1$. Strongly convex and nonconvex rates for both algorithms.

## Sources

- M. Noble, A. Bellet, and A. Dieuleveut, *Differentially private federated learning on heterogeneous data*, Proceedings of the 25th International Conference on Artificial Intelligence and Statistics (AISTATS 2022), PMLR 151 (2022), 10110–10145, [PMLR](https://proceedings.mlr.press/v151/noble22a.html), Section 4, Theorem 4.1 and Theorem 4.2.
