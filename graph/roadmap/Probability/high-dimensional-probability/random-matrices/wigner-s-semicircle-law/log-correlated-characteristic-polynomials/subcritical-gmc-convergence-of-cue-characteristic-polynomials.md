# Convergence of CUE characteristic polynomial powers to 1D Gaussian multiplicative chaos

For a Haar-distributed $N \times N$ unitary matrix $U_N$, the normalized random measures $|\det(I - e^{-i\theta} U_N)|^{\alpha} / \mathbb{E}[|\det(I - e^{-i\theta} U_N)|^{\alpha}]\, d\theta$ converge in distribution throughout the entire subcritical phase $0 < \alpha < 2$ to the 1D Gaussian multiplicative chaos measure of parameter $\gamma = \alpha / \sqrt{2}$ on $S^1$.

Let $U_N$ be Haar-distributed on $U(N)$ ($N \ge 1$), and fix a real exponent $\alpha \in (0, 2)$ (note that because $\operatorname{Var}(\log|\det(I - e^{-i\theta} U_N)|) = \frac{1}{2}\log N + O(1)$, the effective unit-coefficient GMC coupling parameter is $\gamma := \alpha / \sqrt{2} \in (0, \sqrt{2})$, with $0 < \alpha < \sqrt{2}$ being the $L^2$-phase and $0 < \alpha < 2$ the full subcritical $L^1$-phase). Define the normalized random measures on the unit circle $S^1 \cong [0, 2\pi)$ by

$$
\mu_{N, \alpha}^{\mathrm{CUE}}(d\theta) := \frac{\bigl|\det(I - e^{-i\theta} U_N)\bigr|^{\alpha}}{\mathbb{E}\Bigl[\bigl|\det(I - e^{-i\theta} U_N)\bigr|^{\alpha}\Bigr]}\, d\theta.
$$

Let $M_\gamma(d\theta)$ be the 1D subcritical Gaussian multiplicative chaos measure on $S^1$ with parameter $\gamma = \alpha / \sqrt{2}$ constructed from the unit-coefficient log-correlated Gaussian field $h(\theta) = \sqrt{2}\, \operatorname{Re} X(\theta)$ on $S^1$ (where $X(\theta) = -\sum_{k=1}^\infty k^{-1/2} Z_k e^{-ik\theta}$ is the limiting CUE log-characteristic polynomial field, so $h$ has covariance $-\log|e^{i\theta} - e^{i\phi}|$). Then as $N \to \infty$,

$$
\mu_{N, \alpha}^{\mathrm{CUE}} \xrightarrow{d} M_{\alpha / \sqrt{2}}
$$

in the weak topology on the space of finite nonnegative Borel measures on $S^1$ (proved for the $L^2$-phase $0 < \alpha < \sqrt{2}$ by Webb and extended to the complete subcritical regime $0 < \alpha < 2$ by Nikula, Saksman, and Webb).

## Depends on

- [Kahane's theorem on subcritical Gaussian multiplicative chaos](../../../../random-fields/gaussian-multiplicative-chaos/kahane-gaussian-multiplicative-chaos-existence.md)
- [CUE log-characteristic polynomial converges to a 1D log-correlated Gaussian field](cue-log-characteristic-polynomial-log-correlated-limit.md)

## Proof depends on

- [Kahane's theorem on subcritical Gaussian multiplicative chaos](../../../../random-fields/gaussian-multiplicative-chaos/kahane-gaussian-multiplicative-chaos-existence.md)
- [CUE log-characteristic polynomial converges to a 1D log-correlated Gaussian field](cue-log-characteristic-polynomial-log-correlated-limit.md)
- [Fisher–Hartwig Toeplitz determinant asymptotics for CUE characteristic polynomials](fisher-hartwig-toeplitz-asymptotics-for-cue-moments.md)

## Sources

- C. Webb, *The characteristic polynomial of a random unitary matrix and Gaussian multiplicative chaos — the $L^2$-phase*, Electron. J. Probab. 20 (2015), no. 104, 1–21, [DOI](https://doi.org/10.1214/EJP.v20-4296), Section 1, Theorem 1.1.
- M. Nikula, E. Saksman, and C. Webb, *Multiplicative chaos and the characteristic polynomial of the CUE: The $L^1$-phase*, Trans. Amer. Math. Soc. 373 (2020), no. 6, 3905–3965, [DOI](https://doi.org/10.1090/tran/8020), Section 1, Theorem 1.1.
