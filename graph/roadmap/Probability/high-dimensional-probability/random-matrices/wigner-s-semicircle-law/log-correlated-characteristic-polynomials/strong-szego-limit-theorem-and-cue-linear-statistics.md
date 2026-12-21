# Strong Szegő limit theorem and linear statistics of the CUE

For a smooth real symbol $g$ on the unit circle $S^1$, the Toeplitz determinant $\mathbb{E}[\exp(\sum_{j=1}^N g(e^{i\theta_j}))]$ of a Haar-unitary matrix $U_N$ obeys the Strong Szegő limit theorem, implying an unnormalized Gaussian central limit theorem for CUE linear statistics with $H^{1/2}(S^1)$ variance $2 \sum_{k=1}^\infty k |\widehat{g}_k|^2$.

Let $U_N$ be Haar-distributed on $U(N)$ ($N \ge 1$) with eigenvalues $e^{i\theta_1}, \dots, e^{i\theta_N}$, and let $g : S^1 \to \mathbb{R}$ be a real-valued function in the Sobolev space $H^{1/2}(S^1)$ with Fourier coefficients $\widehat{g}_k := \frac{1}{2\pi}\int_0^{2\pi} g(e^{i\theta}) e^{-ik\theta}\, d\theta$ satisfying $\sum_{k \in \mathbb{Z}} |k|\, |\widehat{g}_k|^2 < \infty$ and $\sum_{k \in \mathbb{Z}} |\widehat{g}_k| < \infty$. Define the Toeplitz determinant $D_N(e^g) := \det\bigl(\widehat{(e^g)}_{j - k}\bigr)_{0 \le j, k \le N - 1}$.

1. **Strong Szegő limit theorem:** As $N \to \infty$,

    $$
    \mathbb{E}_{U_N \sim \mathrm{CUE}_N}\!\left[\exp\!\left(\sum_{j=1}^N g(e^{i\theta_j})\right)\right] = D_N(e^g) = (1 + o(1))\, \exp\!\left(N\, \widehat{g}_0 + \sum_{k=1}^\infty k\, |\widehat{g}_k|^2\right).
    $$

2. **CUE linear-statistics central limit theorem:** Consequently, as $N \to \infty$, the unnormalized linear statistic $\sum_{j=1}^N g(e^{i\theta_j}) - N\, \widehat{g}_0$ converges in distribution to a centered real Gaussian random variable $\mathcal{N}\bigl(0,\; \sigma_{H^{1/2}}^2(g)\bigr)$ with $H^{1/2}(S^1)$ variance

    $$
    \sigma_{H^{1/2}}^2(g) = 2 \sum_{k=1}^\infty k\, |\widehat{g}_k|^2 = \frac{1}{4\pi^2} \int_0^{2\pi} \int_0^{2\pi} \left(\frac{g(e^{i\theta}) - g(e^{i\phi})}{2\sin\frac{\theta - \phi}{2}}\right)^2 d\theta\, d\phi,
    $$

    providing the smooth test-function foundation behind the convergence of $\log|\det(I - e^{-i\theta} U_N)|$ to a 1D log-correlated Gaussian field.

## Depends on

- [Logarithm of the characteristic polynomial of a random matrix](log-characteristic-polynomial-field.md)

## Proof depends on

- [Logarithm of the characteristic polynomial of a random matrix](log-characteristic-polynomial-field.md)
- [Circular beta-ensemble, CMV matrices, and Prüfer phases](circular-beta-ensemble-and-prufer-phases.md)

## Sources

- G. Szegő, *On certain Hermitian forms associated with the Fourier series of a positive function*, Comm. Sém. Math. Univ. Lund (1952), Tome Supplémentaire, 228–238.
- B. Simon, *Orthogonal Polynomials on the Unit Circle, Part 1: Classical Theory*, AMS Colloquium Publications 54, American Mathematical Society (2005), [AMS](https://doi.org/10.1090/coll054.1), Chapter 6, Theorem 6.1.1.
- K. Johansson, *On Szegő's asymptotic formula for Toeplitz determinants and generalizations*, Bull. Sci. Math. 112 (1988), no. 3, 257–304.
