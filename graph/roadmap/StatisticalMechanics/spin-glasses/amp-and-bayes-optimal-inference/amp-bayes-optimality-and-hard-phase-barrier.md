# AMP Bayes-optimality and the spinodal hard-phase barrier

The fixed points of Bayes-optimal AMP state evolution coincide identically with the stationary points of the replica-symmetric potential; AMP achieves the information-theoretic MMSE in the easy phase but gets trapped at a strictly suboptimal metastable fixed point in the hard phase.

Consider rank-one symmetric spiked Wigner estimation $Y = \sqrt{\lambda / N}\, X^*(X^*)^\top + Z$ with unit-variance symmetric Gaussian noise ($Z_{ij} \sim \mathcal{N}(0, 1)$ for $i < j$, $Z_{ii} \sim \mathcal{N}(0, 2)$) and i.i.d. prior $P_X$ of second moment $\rho > 0$. Rescaling $Y / \sqrt{N} = \frac{\sqrt{\lambda}}{N} X^*(X^*)^\top + W$ ($W = Z / \sqrt{N} \sim \mathrm{GOE}(N)$), instantiate symmetric AMP $x^{t+1} = (Y / \sqrt{N}) f_t(x^t) - b_t f_{t-1}(x^{t-1})$ with the *Bayes-optimal denoiser* $f_t(x) := \eta_{\mathrm{MMSE}}(x; \lambda, q_t) := \mathbb{E}[X \mid \sqrt{\lambda}\, q_t X + \sqrt{q_t}\, \widetilde{Z} = x]$ (effective scalar channel SNR $\lambda q_t$), where the scalar state-evolution overlap sequence $(q_t)_{t \ge 0}$ obeys

$$
q_{t + 1} = F_\lambda(q_t) := \rho - \operatorname{MMSE}_{P_X}(\lambda q_t) = \mathbb{E}\Bigl[\mathbb{E}\bigl[X \mid \sqrt{\lambda q_t}\, X + \widetilde{Z}\bigr]^2\Bigr], \qquad q_0 = \varepsilon > 0
$$

(initialized with an arbitrarily small positive overlap or spectral initialization above the BBP threshold).

**Theorem (Montanari–Venkataramanan, 2021; Barbier–Macris, 2019; Feng–Venkataramanan–Rush–Samworth, 2022).**

1. (Stationary-point correspondence.) The map $q \mapsto F_\lambda(q)$ is continuous and nondecreasing on $[0, \rho]$, and its fixed points $q = F_\lambda(q)$ coincide **identically** with the stationary points of the replica-symmetric mutual-information potential $i_{\mathrm{RS}}(q; \lambda) = \frac{\lambda}{4}(\rho - q)^2 + I_{P_X}(\lambda q)$:

$$
\frac{\partial}{\partial q}\, i_{\mathrm{RS}}(q; \lambda) = \frac{\lambda}{2}\bigl(q - F_\lambda(q)\bigr) = 0 \qquad \Longleftrightarrow \qquad q = F_\lambda(q).
$$

2. (Monotone convergence to the smallest fixed point.) Starting from $q_0 \downarrow 0^+$, the state-evolution iterates $q_t$ increase monotonically to $q_{\mathrm{AMP}}(\lambda) := \inf\{q \in (0, \rho] : q = F_\lambda(q)\}$ (with $q_{\mathrm{AMP}}(\lambda) = 0$ if $F_\lambda(q) < q$ for all small $q > 0$, i.e. below the BBP stability threshold $\lambda \rho^2 \le 1$ for zero-mean priors). By Bayati–Montanari state evolution, the AMP estimator $\hat{X}^{(t)} = f_t(x^t)$ achieves asymptotic matrix MSE $\lim_{t \to \infty} \lim_{N \to \infty} N^{-2} \mathbb{E}[\|X^*(X^*)^\top - \hat{X}^{(t)}(\hat{X}^{(t)})^\top\|_F^2] = \rho^2 - q_{\mathrm{AMP}}(\lambda)^2$.

3. (Regimes where AMP is and is not Bayes-optimal.) Let $\lambda$ be a point at which $\lambda \mapsto \min_{q \in [0, \rho]} i_{\mathrm{RS}}(q; \lambda)$ is differentiable, which excludes at most countably many values. The minimizer is then unique; let $q_{\mathrm{IT}}(\lambda) = \arg\min_{q \in [0, \rho]} i_{\mathrm{RS}}(q; \lambda)$ denote the information-theoretic Bayes-optimal overlap:
   - (*Bayes-optimal / easy phase*): whenever $q_{\mathrm{AMP}}(\lambda) = q_{\mathrm{IT}}(\lambda)$, AMP attains the exact information-theoretic Bayes-optimal MMSE $\rho^2 - q_{\mathrm{IT}}(\lambda)^2$;
   - (*Hard / spinodal phase*): when $i_{\mathrm{RS}}(\cdot; \lambda)$ has a local minimizer $q_{\mathrm{AMP}}(\lambda) < q_{\mathrm{IT}}(\lambda)$ strictly separated from the global minimizer $q_{\mathrm{IT}}(\lambda)$, AMP gets trapped at $q_{\mathrm{AMP}}(\lambda)$ with strictly suboptimal MSE $\rho^2 - q_{\mathrm{AMP}}(\lambda)^2 > \rho^2 - q_{\mathrm{IT}}(\lambda)^2$.

## Depends on

- [Joint state evolution for symmetric AMP](symmetric-amp-joint-state-evolution.md): state evolution tracking the empirical law of symmetric AMP iterates
- [Replica-symmetric mutual-information limit for rank-one matrix estimation](rank-one-matrix-estimation-mutual-information-limit.md): replica-symmetric potential $i_{\mathrm{RS}}(q;\lambda)$ and information-theoretic optimizer $q_{\mathrm{IT}}$
- [Bayes-optimal matrix MMSE for rank-one estimation](rank-one-matrix-estimation-mmse-limit.md): limit $\rho^2-q_{\mathrm{IT}}^2$ of the off-diagonal Bayes error from off-diagonal observations, at the differentiability points in item 3
- [Guo–Shamai–Verdú I-MMSE identity for Gaussian channels](i-mmse-relation-for-gaussian-channels.md): I-MMSE identity $I'_{P_X}(\gamma) = \frac{1}{2}\operatorname{MMSE}_{P_X}(\gamma)$ equating stationarity with $q = F_\lambda(q)$
- [Spiked Wigner model and the BBP spectral phase transition](spiked-wigner-model-and-bbp-spectral-transition.md): BBP spectral initialization threshold $\lambda = 1$ for zero-mean unit-variance priors

## Proof depends on

- [Guo–Shamai–Verdú I-MMSE identity for Gaussian channels](i-mmse-relation-for-gaussian-channels.md): differentiating $i_{\mathrm{RS}}(q; \lambda)$ to obtain $\frac{\lambda}{2}(q - F_\lambda(q))$
- [Joint state evolution for symmetric AMP](symmetric-amp-joint-state-evolution.md): identifying the limiting MSE of Bayes-optimal AMP with $\rho^2 - q_t^2$
- [Replica-symmetric mutual-information limit for rank-one matrix estimation](rank-one-matrix-estimation-mutual-information-limit.md): comparing $q_{\mathrm{AMP}}(\lambda)$ with the global minimizer $q_{\mathrm{IT}}(\lambda)$
- [Bayes-optimal matrix MMSE for rank-one estimation](rank-one-matrix-estimation-mmse-limit.md): identifies the off-diagonal optimum with $\rho^2-q_{\mathrm{IT}}(\lambda)^2$ at differentiability points, for observations above the diagonal
- **From off-diagonal to full observations:** the entries $Y_{ii}$ and the diagonal part of the Frobenius loss do not change this limit. Given $X^*$, the $Y_{ii}$ are independent of the off-diagonal entries, so they add at most $N\,I(X_1^*;Y_{11})$ to the mutual information. This is $o(N)$, because $Y_{11}$ observes $(X_1^*)^2$ at signal-to-noise ratio $\lambda/(2N)\to0$ and $\mathbb E[(X_1^*)^2]<\infty$. The mutual information per coordinate is concave in $\lambda$, so its derivative converges at differentiability points; the diagonal error contributes at most $N^{-1}\mathbb E\bigl[((X_1^*)^2-\mathbb E[(X_1^*)^2\mid Y_{11}])^2\bigr]\to0$ to the Frobenius loss and a quarter of that to the derivative, and the I-MMSE identity gives the same limit $\rho^2-q_{\mathrm{IT}}(\lambda)^2$ for the full matrix error

## Background

- [Replica-symmetric free-entropy formula for high-dimensional generalized linear models](generalized-linear-model-replica-symmetric-free-entropy.md) and [Bayes-optimal matrix MMSE in high-dimensional generalized linear models](generalized-linear-model-matrix-mmse.md): the generalized-linear-model free-entropy and matrix-MMSE limits behind the analogous GAMP analysis
- [Low-degree threshold of the spiked Wigner model](../../../Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/spiked-wigner-low-degree-threshold.md): low-degree polynomial barrier at $\lambda = 1$ matching the AMP hard-phase threshold

## Sources

- A. Montanari and R. Venkataramanan, "Estimation of low-rank matrices via approximate message passing", *The Annals of Statistics* 49 (2021), 321–345, Theorems 2.1 and 2.3, [doi:10.1214/20-AOS1958](https://doi.org/10.1214/20-AOS1958).
- O. Y. Feng, R. Venkataramanan, C. Rush, and R. J. Samworth, "A Unifying Tutorial on Approximate Message Passing", *Foundations and Trends in Machine Learning* 15 (2022), 335–536, §4, [doi:10.1561/2200000092](https://doi.org/10.1561/2200000092).
- J. Barbier and N. Macris, "The adaptive interpolation method: a simple scheme to prove replica formulas in Bayesian inference", *Probability Theory and Related Fields* 174 (2019), 1133–1185, §1.3, [doi:10.1007/s00440-018-0879-0](https://doi.org/10.1007/s00440-018-0879-0).
