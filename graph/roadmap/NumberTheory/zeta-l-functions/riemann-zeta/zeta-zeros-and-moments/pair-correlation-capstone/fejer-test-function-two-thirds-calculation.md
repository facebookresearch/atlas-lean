# Fejér test-function evaluation for Montgomery's two-thirds simple-zeros bound

Testing Montgomery's form factor against the Fejér Fourier pair $r_\lambda(u) = (\sin(\pi\lambda u)/(\pi\lambda u))^2$ and $\widehat{r_\lambda}(\alpha) = \lambda^{-1}(1 - |\alpha|/\lambda)_+$ yields the exact integral $\frac{1}{\lambda} + \frac{\lambda}{3} \to \frac{4}{3}$ as $\lambda \uparrow 1$ and the multiplicity-square bound $\limsup \frac{1}{N(T)}\sum m_\rho^2 \le \frac{4}{3}$ under RH.

For every real $\lambda \in (0, 1]$, define the rescaled Fejér test pair

$$
r_\lambda(u) := \left(\frac{\sin(\pi\lambda u)}{\pi\lambda u}\right)^2 \quad (u \ne 0),\quad r_\lambda(0) := 1,
\qquad
\widehat{r_\lambda}(\alpha) := \frac{1}{\lambda}\max\!\left(0,\, 1 - \frac{|\alpha|}{\lambda}\right).
$$

Then:

1. **Fourier-pair and positivity properties**: For every $\lambda \in (0, 1]$, $r_\lambda \in L^1(\mathbb{R})$ satisfies $r_\lambda(u) \ge 0$ for all $u \in \mathbb{R}$, $r_\lambda(0) = 1$, $\operatorname{supp}(\widehat{r_\lambda}) = [-\lambda, \lambda] \subseteq [-1, 1]$, and $\int_{-\lambda}^{\lambda} \widehat{r_\lambda}(\alpha) e^{2\pi i \alpha u}\,d\alpha = r_\lambda(u)$.

2. **Exact form-factor evaluation**: For every $\lambda \in (0, 1]$,

$$
\widehat{r_\lambda}(0) + \int_{-\lambda}^{\lambda} |\alpha|\,\widehat{r_\lambda}(\alpha)\,d\alpha = \frac{1}{\lambda} + \frac{\lambda}{3},
$$

whose minimum over $\lambda \in (0, 1]$ is $\frac{4}{3}$, attained at $\lambda = 1$ (the unit Fejér kernel $\widehat{r_1}(\alpha) = (1 - |\alpha|)_+$ supported on $[-1, 1]$).

3. **Multiplicity-square upper bound under RH**: Assuming the Riemann hypothesis, evaluating Montgomery's form factor against $\widehat{r_\lambda}$ on $[-\lambda, \lambda]$ for $\lambda \in (0, 1)$ and letting $\lambda \uparrow 1$ yields

$$
\limsup_{T \to \infty} \frac{1}{N(T)} \sum_{\substack{\text{distinct } \rho \\ 0 < \gamma \le T}} m_\rho^2 \le \frac{4}{3},
$$

which combines with the integer inequality $\mathbf{1}_{m = 1} \ge 2m - m^2$ to yield Montgomery's two-thirds simple-zeros lower bound under RH.

## Proof sketch

For (1), $\mathbf{1}_{[-\lambda/2, \lambda/2]} * \mathbf{1}_{[-\lambda/2, \lambda/2]}(\alpha) = \lambda (1 - |\alpha|/\lambda)_+$, so scaling by $\lambda^{-2}$ gives $\widehat{r_\lambda}(\alpha) = \lambda^{-1}(1 - |\alpha|/\lambda)_+$ as the Fourier transform of $\bigl(\frac{\sin(\pi\lambda u)}{\pi\lambda u}\bigr)^2$, which is nonnegative everywhere and equals $1$ at $u = 0$.

For (2), $\widehat{r_\lambda}(0) = 1/\lambda$, and by symmetry of the integrand,

$$
\int_{-\lambda}^{\lambda} |\alpha|\,\widehat{r_\lambda}(\alpha)\,d\alpha = \frac{2}{\lambda} \int_0^\lambda \alpha\left(1 - \frac{\alpha}{\lambda}\right) d\alpha = \frac{2}{\lambda}\left(\frac{\lambda^2}{2} - \frac{\lambda^2}{3}\right) = \frac{\lambda}{3}.
$$

On $(0, 1]$, $\frac{d}{d\lambda}\bigl(\frac{1}{\lambda} + \frac{\lambda}{3}\bigr) = -\frac{1}{\lambda^2} + \frac{1}{3} < 0$, so the unique minimum on $(0, 1]$ occurs at $\lambda = 1$ with value $1 + \frac{1}{3} = \frac{4}{3}$.

For (3), fix $\lambda \in (0, 1)$ so $\operatorname{supp}(\widehat{r_\lambda}) = [-\lambda, \lambda] \subset (-1, 1)$ lies strictly inside the uniform validity range of Montgomery's pair-correlation theorem. Since $r_\lambda(u) \ge 0$ and $w(u) = 4/(4 + u^2) > 0$ with $r_\lambda(0) w(0) = 1$, discarding all off-diagonal pairs $\gamma \ne \gamma'$ yields

$$
\sum_{\substack{\text{distinct } \rho \\ 0 < \gamma \le T}} m_\rho^2 \le \sum_{\substack{0 < \gamma \le T \\ 0 < \gamma' \le T}} r_\lambda\!\left(\frac{\log T}{2\pi}(\gamma - \gamma')\right) w(\gamma - \gamma') = \frac{T}{2\pi}\log T \int_{-\lambda}^{\lambda} \widehat{r_\lambda}(\alpha) F(\alpha, T)\,d\alpha.
$$

Substituting Montgomery's asymptotic $F(\alpha, T) = (1 + o(1)) T^{-2|\alpha|}\log T + |\alpha| + o(1)$ uniformly on $[-\lambda, \lambda]$ and evaluating

$$
\int_{-\lambda}^{\lambda} \widehat{r_\lambda}(\alpha) T^{-2|\alpha|}\log T\,d\alpha = \frac{2}{\lambda} \int_0^\lambda \left(1 - \frac{\alpha}{\lambda}\right) e^{-2\alpha\log T}\log T\,d\alpha = \frac{1}{\lambda} + O_\lambda\!\left(\frac{1}{\log T}\right)
$$

together with $N(T) = (1 + o(1))\frac{T}{2\pi}\log T$ from the Riemann–von Mangoldt formula yields $\limsup_{T \to \infty} \frac{1}{N(T)} \sum m_\rho^2 \le \frac{1}{\lambda} + \frac{\lambda}{3}$. Letting $\lambda \uparrow 1$ gives $\le \frac{4}{3}$.

## Depends on

- [Montgomery's pair-correlation form factor $F(\alpha, T)$](../pair-correlation-and-zero-statistics/montgomery-form-factor.md)
- [Fourier duality and nonnegativity of the pair-correlation kernel and form factor](pair-correlation-kernel-fourier-duality.md)
- [Zero-counting function of the Riemann zeta function](../../zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/zeta-zero-count.md)
- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)

## Proof depends on

- [Montgomery's pair-correlation form factor $F(\alpha, T)$](../pair-correlation-and-zero-statistics/montgomery-form-factor.md)
- [Zero-counting function of the Riemann zeta function](../../zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/zeta-zero-count.md)
- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)
- [Montgomery's pair-correlation theorem for $|\alpha| < 1$](../pair-correlation-and-zero-statistics/montgomery-pair-correlation-theorem.md)
- [Fourier duality and nonnegativity of the pair-correlation kernel and form factor](pair-correlation-kernel-fourier-duality.md)
- [Riemann–von Mangoldt formula for $N(T)$](../explicit-formulas-and-zero-distribution/riemann-von-mangoldt-formula.md)
- [The Fejér kernel](../../../../../Analysis/harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-kernel.md)

## Sources

- H. L. Montgomery, *The pair correlation of zeros of the zeta function*, in *Analytic Number Theory* (St. Louis, 1972), [Proc. Symp. Pure Math. 24 (1973), 181–193](https://public.websites.umich.edu/~hlm/paircor1.pdf), Corollary 1 equation (6), p. 182.
- D. A. Goldston, *Notes on pair correlation of zeros and prime numbers*, in *Recent Perspectives in Random Matrix Theory and Number Theory*, [LMS Lecture Note Series 322, Cambridge University Press (2005), 79–110](https://doi.org/10.1017/CBO9780511550492.005) ([arXiv:math/0412313](https://arxiv.org/abs/math/0412313)), Section 5, equations (5.4)–(5.7) and Theorem 2.
