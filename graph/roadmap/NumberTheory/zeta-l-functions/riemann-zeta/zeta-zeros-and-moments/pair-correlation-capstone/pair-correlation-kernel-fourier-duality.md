# Fourier duality and nonnegativity of the pair-correlation kernel and form factor

Under the Riemann hypothesis, Montgomery's form factor $F(\alpha, T)$ is pointwise nonnegative for all $\alpha \in \mathbb{R}$ and $T \ge 2$, and the shifted pair-correlation distribution $\delta_0 + K$ with $K(u) = 1 - (\sin(\pi u)/(\pi u))^2$ is Fourier-dual to $\delta_0 + F_{\mathrm{GUE}}$ with $F_{\mathrm{GUE}}(\alpha) = \min(|\alpha|, 1) \ge 0$.

Define the pair-correlation kernel $K \colon \mathbb{R} \to \mathbb{R}$ and idealized GUE form factor $F_{\mathrm{GUE}} \colon \mathbb{R} \to \mathbb{R}$ by

$$
K(u) := \begin{cases} 1 - \left(\dfrac{\sin(\pi u)}{\pi u}\right)^2 & \text{if } u \ne 0, \\ 0 & \text{if } u = 0, \end{cases}
\qquad
F_{\mathrm{GUE}}(\alpha) := \min(|\alpha|, 1) = \begin{cases} |\alpha| & \text{if } |\alpha| \le 1, \\ 1 & \text{if } |\alpha| \ge 1. \end{cases}
$$

Then:

1. **Pointwise nonnegativity of $F(\alpha, T)$ under RH**: Assuming the Riemann hypothesis, for every real $T \ge 2$ and every real $\alpha \in \mathbb{R}$, Montgomery's form factor satisfies $F(\alpha, T) \ge 0$, with the exact integral representation (Goldston 2005, Section 8, proof of Theorem 6)

$$
F(\alpha, T) = \left(\frac{T}{2\pi}\log T\right)^{-1} \int_{-\infty}^{\infty} e^{-2|x|} \left|\sum_{0 < \gamma \le T} e^{i(x + \alpha\log T)\gamma}\right|^2 dx \ge 0.
$$

2. **Nonnegativity of $F_{\mathrm{GUE}}$**: $0 \le F_{\mathrm{GUE}}(\alpha) \le 1$ for all $\alpha \in \mathbb{R}$.

3. **Distributional Fourier duality**: For every even Schwartz function $r \in \mathcal{S}(\mathbb{R})$ with Fourier transform $\hat{r}(\alpha) = \int_{-\infty}^{\infty} r(u) e^{-2\pi i \alpha u}\,du$,

$$
r(0) + \int_{-\infty}^{\infty} r(u) K(u)\,du = \hat{r}(0) + \int_{-\infty}^{\infty} \hat{r}(\alpha) F_{\mathrm{GUE}}(\alpha)\,d\alpha.
$$

In distributional notation, the Fourier transform of $\delta_0(u) + K(u)$ is $\delta_0(\alpha) + F_{\mathrm{GUE}}(\alpha)$.

## Proof sketch

For (1), direct integration of the exponential gives

$$
\int_{-\infty}^{\infty} e^{-2|x|} e^{ixu}\,dx = \int_0^\infty e^{-(2 - iu)x}\,dx + \int_0^\infty e^{-(2 + iu)x}\,dx = \frac{1}{2 - iu} + \frac{1}{2 + iu} = \frac{4}{4 + u^2} = w(u)
$$

for every $u \in \mathbb{R}$. Substituting $u = \gamma - \gamma'$ and $T^{i\alpha(\gamma - \gamma')} = e^{i\alpha(\log T)(\gamma - \gamma')}$ into the definition of $F(\alpha, T)$ and interchanging the finite double sum with the absolutely convergent integral yields the squared-modulus formula, which is manifestly $\ge 0$ since $e^{-2|x|} > 0$ and $\frac{T}{2\pi}\log T > 0$ for $T \ge 2$.

For (2), $F_{\mathrm{GUE}}(\alpha) = \min(|\alpha|, 1) \ge 0$ immediately since $|\alpha| \ge 0$ and $1 > 0$.

For (3), let $\phi(u) := \frac{\sin(\pi u)}{\pi u}$ (with $\phi(0) = 1$), whose Fourier transform is $\hat{\phi} = \mathbf{1}_{[-1/2, 1/2]}$. By the convolution theorem, the Fourier transform of $\phi(u)^2 = \bigl(\frac{\sin(\pi u)}{\pi u}\bigr)^2$ is the triangular Fejér function

$$
\widehat{\phi^2}(\alpha) = (\mathbf{1}_{[-1/2, 1/2]} * \mathbf{1}_{[-1/2, 1/2]})(\alpha) = (1 - |\alpha|)_+ = 1 - F_{\mathrm{GUE}}(\alpha).
$$

Using Fourier inversion $\int_{-\infty}^{\infty} r(u)\,du = \hat{r}(0)$, $\int_{-\infty}^{\infty} \hat{r}(\alpha)\,d\alpha = r(0)$, and Plancherel's identity $\int_{-\infty}^{\infty} r(u) \phi(u)^2\,du = \int_{-\infty}^{\infty} \hat{r}(\alpha) (1 - F_{\mathrm{GUE}}(\alpha))\,d\alpha$, we obtain

$$
r(0) + \int_{-\infty}^{\infty} r(u)\bigl(1 - \phi(u)^2\bigr)\,du = r(0) + \hat{r}(0) - \int_{-\infty}^{\infty} \hat{r}(\alpha)\bigl(1 - F_{\mathrm{GUE}}(\alpha)\bigr)\,d\alpha = \hat{r}(0) + \int_{-\infty}^{\infty} \hat{r}(\alpha) F_{\mathrm{GUE}}(\alpha)\,d\alpha.
$$

## Depends on

- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)
- [Montgomery's pair-correlation form factor $F(\alpha, T)$](../pair-correlation-and-zero-statistics/montgomery-form-factor.md)
- [Fourier inversion formula](../../../../../Analysis/harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [Gaudin–Mehta sine-kernel limit of the GUE kernel at the origin](../../../../../Probability/point-processes/determinantal-spectral-processes/gaudin-mehta-sine-kernel-limit.md)

## Proof depends on

- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)
- [Montgomery's pair-correlation form factor $F(\alpha, T)$](../pair-correlation-and-zero-statistics/montgomery-form-factor.md)
- [Fourier inversion formula](../../../../../Analysis/harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [Gaudin–Mehta sine-kernel limit of the GUE kernel at the origin](../../../../../Probability/point-processes/determinantal-spectral-processes/gaudin-mehta-sine-kernel-limit.md)

## Sources

- H. L. Montgomery, *The pair correlation of zeros of the zeta function*, in *Analytic Number Theory* (St. Louis, 1972), [Proc. Symp. Pure Math. 24 (1973), 181–193](https://public.websites.umich.edu/~hlm/paircor1.pdf), Section 1, p. 183, and equation (26), p. 188.
- D. A. Goldston, *Notes on pair correlation of zeros and prime numbers*, in *Recent Perspectives in Random Matrix Theory and Number Theory*, [LMS Lecture Note Series 322, Cambridge University Press (2005), 79–110](https://doi.org/10.1017/CBO9780511550492.005) ([arXiv:math/0412313](https://arxiv.org/abs/math/0412313)), Section 4 (Theorem 1), Section 5 (equation (5.4)), and Section 8 (proof of Theorem 6).
