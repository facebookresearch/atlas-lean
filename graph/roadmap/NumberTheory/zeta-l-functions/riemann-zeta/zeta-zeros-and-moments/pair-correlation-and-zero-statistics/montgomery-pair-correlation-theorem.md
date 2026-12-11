# Montgomery's pair-correlation theorem for $|\alpha| < 1$

Assuming the Riemann hypothesis, Montgomery's form factor satisfies $F(\alpha, T) = (1 + o(1)) T^{-2|\alpha|} \log T + |\alpha| + o(1)$ uniformly for $|\alpha| \le 1 - \varepsilon$, determining pair-correlation sums for test functions whose Fourier transforms are supported in $(-1, 1)$.

Assume the Riemann hypothesis. Then for every fixed $\varepsilon \in (0, 1)$, uniformly for real $\alpha$ with $|\alpha| \le 1 - \varepsilon$,

$$
F(\alpha, T) = \bigl(1 + o(1)\bigr) T^{-2|\alpha|} \log T + |\alpha| + o(1)
\qquad (T \to \infty).
$$

Consequently, for every function $r \in L^1(\mathbb{R})$ whose Fourier transform $\hat{r}(\alpha) = \int_{-\infty}^{\infty} r(u) e^{-2\pi i \alpha u}\,du$ is continuous and has compact support contained in $(-1, 1)$,

$$
\sum_{\substack{0 < \gamma \le T \\ 0 < \gamma' \le T}} r\!\left(\frac{\log T}{2\pi}(\gamma - \gamma')\right) w(\gamma - \gamma')
= \frac{T}{2\pi} \log T \left(r(0) + \int_{-\infty}^{\infty} r(u)\left(1 - \left(\frac{\sin(\pi u)}{\pi u}\right)^2\right) du + o(1)\right)
$$

as $T \to \infty$, where $w(u) = 4 / (4 + u^2)$ and $\sin(\pi u)/(\pi u)$ is understood to equal $1$ at $u = 0$.

## Depends on

- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)
- [Montgomery's pair-correlation form factor $F(\alpha, T)$](montgomery-form-factor.md)
- [Zero-counting function of the Riemann zeta function](../../zeros-of-the-riemann-zeta-function/zeta-zero-count.md)

## Proof depends on

- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)
- [Montgomery's pair-correlation form factor $F(\alpha, T)$](montgomery-form-factor.md)
- [Zero-counting function of the Riemann zeta function](../../zeros-of-the-riemann-zeta-function/zeta-zero-count.md)
- [Weil explicit formula for the zeta zero configuration](../../zeros-of-the-riemann-zeta-function/weil-explicit-formula-for-zeta.md)
- [Riemann–von Mangoldt formula for $N(T)$](../explicit-formulas-and-zero-distribution/riemann-von-mangoldt-formula.md)

## Expansion

Break the proof into: (1) deriving Montgomery's explicit formula (1973, Section 2) under RH expressing $(2\sigma - 1)\sum_\gamma \frac{x^{i\gamma}}{(\sigma - 1/2)^2 + (t - \gamma)^2}$ at $\sigma = \tfrac{3}{2}$ in terms of a prime-power Dirichlet series $\sum_{n} \Lambda(n) n^{-it} \min\bigl((x/n)^{-1/2}, (n/x)^{-3/2}\bigr)$ plus a $t$-dependent archimedean term of size $O(\log t)$; (2) integrating the squared modulus over $t \in [0, T]$ with $x = T^\alpha$ for $0 \le \alpha \le 1 - \varepsilon$; (3) evaluating the prime side via the Montgomery–Vaughan mean-value theorem for Dirichlet polynomials to isolate the diagonal sum $\sum_{n \le x} \Lambda(n)^2 n^{-2} (n/x)^2 + \dots \sim \alpha \frac{T}{2\pi}\log T$ while showing off-diagonal terms are $o(T\log T)$ when $x \le T^{1-\varepsilon}$; (4) evaluating the archimedean square integral to yield $(1 + o(1)) T^{-2\alpha} \log T$; and (5) deducing the test-function corollary by Plancherel's identity.

## Sources

- H. L. Montgomery, *The pair correlation of zeros of the zeta function*, in *Analytic Number Theory* (St. Louis, 1972), [Proc. Symp. Pure Math. 24 (1973), 181–193](https://public.websites.umich.edu/~hlm/paircor1.pdf), Theorem and equation (3), pp. 181–182.
- D. A. Goldston and H. L. Montgomery, *Pair correlation of zeros and primes in short intervals*, in *Analytic Number Theory and Diophantine Problems*, Progress in Mathematics 70, Birkhäuser (1987), pp. 183–203, Lemma 8.
