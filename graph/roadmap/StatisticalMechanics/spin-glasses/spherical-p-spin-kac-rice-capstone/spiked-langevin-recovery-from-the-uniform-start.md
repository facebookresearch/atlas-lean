# Order-one-time recovery from the uniform start above the threshold (k − 2)/2

For $k > 2$ and $\lambda = N^\alpha$ with $\alpha > (k-2)/2$, Langevin dynamics and gradient descent for the spiked spherical Hamiltonian, started uniformly on the upper hemisphere, reach correlation $1 - \varepsilon$ with the planted direction in order-one time, with probability tending to one, $\mathbb P$-almost surely.

**Theorem (Ben Arous–Gheissari–Jagannath, Theorem 2.1(1)).** In the setting of [Langevin dynamics for a spiked isotropic spin-glass Hamiltonian on the sphere](spiked-spherical-langevin-dynamics.md), fix $\xi$, $\beta \in (0, \infty) \cup \{\infty\}$ and an integer $k > 2$, and let $\lambda = N^\alpha$ with $\alpha > (k-2)/2$. Let $\mathrm{vol}^+$ be the normalized volume measure on $\mathcal S^N \cap \{x_1 > 0\}$. Then for every $\varepsilon > 0$ there is a $T_0$ such that for every $T \ge T_0$,

$$\lim_{N\to\infty} \int_{\{x_1 > 0\}} Q_x\Bigl(\min_{t \in [T_0, T]} m_N(X_t^\beta) \ge 1 - \varepsilon\Bigr)\, d\mathrm{vol}^+(x) = 1 \qquad \mathbb P\text{-almost surely}.$$

## Depends on

- [Langevin dynamics for a spiked isotropic spin-glass Hamiltonian on the sphere](spiked-spherical-langevin-dynamics.md)

## Proof depends on

- [Order-one-time strong recovery under the conditions on initial data](spiked-langevin-recovery-under-initial-data-conditions.md)
- [The upper-hemisphere volume measure satisfies the conditions on initial data](upper-hemisphere-volume-measure-satisfies-the-conditions.md)

## Background

- [Spiked Gaussian tensor model and maximum-likelihood landscape](../kac-rice-and-random-landscapes/spiked-tensor-model-and-mle-landscape.md): the spiked Gaussian $p$-tensor landscape $f$ on the unit sphere; for integer $k = p$ and $u = e_1$, $H(x) = -N f(x/\sqrt N)$ is the case $\xi(t) = t^k/2$
- [Equatorial vanishing obstruction for degree-p rank-one spikes (p >= 3)](spiked-p3-equatorial-band-obstruction.md): the vanishing curvature of the spike near the equator, where the uniform start has correlation of order $N^{-1/2}$
- [Low-degree hardness of tensor principal component analysis](../../../Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/tensor-pca-low-degree-hardness.md): low-degree polynomial algorithmic threshold $\lambda \asymp N^{(p-2)/4}$ for spiked tensor PCA

## Remarks

The source's claims beyond the statement above. "Theorem 2.1 is an immediate corollary of Theorems 2.4–2.5 combined with the following theorem", Theorem 2.7 (§2.3). "We first pause to comment on the special case of $\xi(t) = t^k$ with $k$ integer, corresponding to maximum likelihood estimation for tensor PCA. The thresholds of Theorem 2.1 improve upon the rigorously known threshold for Approximate Message Passing and Tensor Power Iteration, and the $(k-2)/2$ threshold matches the conjectured threshold for those algorithms." "These thresholds correspond to the signal-to-noise ratios for which the second derivative of $N\lambda\phi$ diverges at points of correlation $m_N(x) = \Theta(N^{-1/2})$ (the asymptotic support of $dx$)." (§2.1). Theorem 2.1(2): "If $k < 2$, $\beta < \infty$, and $\lambda$ is a large enough constant, there exists $T_0$ such that for all $T \ge T_0$, $\lim_{\epsilon \to 0} \liminf_{N \to \infty} \int_{x_1 > 0} Q_x\bigl(\min_{t \in [T_0, T]} m_N(X_t^\beta) \ge \epsilon\bigr)\, dx = 1$, $\mathbb P$-a.s." (§2.1).

## Sources

- G. Ben Arous, R. Gheissari and A. Jagannath, "Algorithmic thresholds for tensor PCA", *The Annals of Probability* 48 (2020), 2052–2087, [doi:10.1214/19-AOP1415](https://doi.org/10.1214/19-AOP1415); numbering of arXiv:1808.00921v2 ([arXiv](https://arxiv.org/abs/1808.00921v2)): §2.1, Theorem 2.1(1), deduced in §2.3 from Theorems 2.4 and 2.7; the integral is against the normalized volume measure on the upper hemisphere, the measure of Theorem 2.7, where the source writes $\int_{x_1 > 0} \cdots\, dx$.
