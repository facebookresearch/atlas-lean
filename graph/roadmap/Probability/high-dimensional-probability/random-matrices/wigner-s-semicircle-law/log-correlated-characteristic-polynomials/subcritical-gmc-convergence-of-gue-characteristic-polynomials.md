# Convergence of GUE characteristic polynomial powers to 1D Gaussian multiplicative chaos

For an $N \times N$ GUE matrix $H_N$ restricted to any compact bulk interval $I \subset (-2, 2)$, the normalized powers $|\det(H_N - x I)|^{\alpha} / \mathbb{E}[|\det(H_N - x I)|^{\alpha}]\, dx$ converge in distribution in the subcritical $L^2$-phase $0 < \alpha < \sqrt{2}$ to 1D Gaussian multiplicative chaos on $I$.

Let $H_N$ be an $N \times N$ normalized GUE random matrix ($N \ge 1$, semicircle support $[-2, 2]$), fix a compact bulk interval $I \subset (-2, 2)$, and fix a real exponent $\alpha \in (0, \sqrt{2})$ (corresponding to effective unit-coefficient GMC coupling $\gamma = \alpha / \sqrt{2} \in (0, 1)$, the $L^2$-phase in dimension $d = 1$). Define the normalized random Borel measures on $I$ by

$$
\mu_{N, \alpha}^{\mathrm{GUE}}(dx) := \frac{\bigl|\det(H_N - x I)\bigr|^{\alpha}}{\mathbb{E}\Bigl[\bigl|\det(H_N - x I)\bigr|^{\alpha}\Bigr]}\, dx, \qquad x \in I.
$$

Let $M_{\alpha / \sqrt{2}}^{\mathrm{sc}}(dx)$ be the 1D subcritical Gaussian multiplicative chaos measure on $I$ constructed from the centered log-correlated Gaussian field on $(-2, 2)$ with covariance kernel $K(x, y) = -\log|x - y|$ (equivalently, coupling $\alpha$ against the GUE log-characteristic polynomial limit of covariance $-\frac{1}{2}\log|x - y|$). Then as $N \to \infty$,

$$
\mu_{N, \alpha}^{\mathrm{GUE}} \xrightarrow{d} M_{\alpha / \sqrt{2}}^{\mathrm{sc}}
$$

in the weak topology on finite nonnegative Borel measures on $I$.

## Depends on

- [Kahane's theorem on subcritical Gaussian multiplicative chaos](../../../../random-fields/gaussian-multiplicative-chaos/kahane-gaussian-multiplicative-chaos-existence.md)
- [Hermitian Wigner and beta-ensemble log-characteristic polynomials as log-correlated fields](gue-and-wigner-log-characteristic-polynomial-log-correlated-limit.md)

## Proof depends on

- [Kahane's theorem on subcritical Gaussian multiplicative chaos](../../../../random-fields/gaussian-multiplicative-chaos/kahane-gaussian-multiplicative-chaos-existence.md)
- [Hermitian Wigner and beta-ensemble log-characteristic polynomials as log-correlated fields](gue-and-wigner-log-characteristic-polynomial-log-correlated-limit.md)
- [Determinantal structure of GUE eigenvalues with the Hermite kernel](../../../../point-processes/determinantal-spectral-processes/gue-hermite-kernel-and-gaudin-mehta-sine-limit.md)

## Sources

- N. Berestycki, C. Webb, and M. D. Wong, *Random Hermitian matrices and Gaussian multiplicative chaos*, Probab. Theory Related Fields 172 (2018), no. 1–2, 103–189, [DOI](https://doi.org/10.1007/s00440-017-0806-9), Section 1, Theorem 1.1.
