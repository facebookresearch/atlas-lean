# Quantitative Halász–Granville–Soundararajan upper bound for multiplicative sums

For every $1$-bounded multiplicative function $f$, every $x \ge 3$, and every $T \ge 1$, the mean value $\frac{1}{x}|\sum_{n \le x} f(n)|$ decays at least as $O\bigl((1 + M) e^{-M} + T^{-1} + \frac{\log\log x}{\log x}\bigr)$, where $M = M(f; x, T)$ is the minimal squared pretentious distance over $|t| \le 2T$.

Let $f \colon \mathbb{N} \to \mathbb{C}$ be a multiplicative function satisfying $|f(n)| \le 1$ for all $n \ge 1$. For real $x \ge 3$ and $T \ge 1$, put

$$
M := M(f; x, T) = \min_{|t| \le 2T} \sum_{p \le x} \frac{1 - \operatorname{Re}\bigl(f(p) p^{-it}\bigr)}{p}.
$$

Then there exists an absolute constant $C > 0$ such that

$$
\frac{1}{x}\left|\sum_{n \le x} f(n)\right| \le C\left((1 + M) e^{-M} + \frac{1}{T} + \frac{\log\log x}{\log x}\right).
$$

When $f$ is completely multiplicative, Granville and Soundararajan (2003, Corollary 1) proved the explicit leading form $\frac{1}{x}\bigl|\sum_{n \le x} f(n)\bigr| \le \bigl(M + \frac{12}{7}\bigr) e^{\gamma - M} + O\bigl(\frac{1}{T} + \frac{\log\log x}{\log x}\bigr)$, where $\gamma$ is the Euler–Mascheroni constant, and showed that the factor $(1 + M)$ multiplying $e^{-M}$ is sharp.

## Depends on

- [1-bounded function](../../arithmetic-functions/multiplicative-functions/mean-values-and-correlations/multiplicative-functions-in-short-intervals/is-one-bounded.md)
- [Multiplicative arithmetic functions](../../arithmetic-functions/multiplicative-functions/completely-multiplicative-functions/is-multiplicative.md)
- [Pretentious distance between $1$-bounded multiplicative functions](pretentious-distance-multiplicative.md)

## Proof depends on

- [1-bounded function](../../arithmetic-functions/multiplicative-functions/mean-values-and-correlations/multiplicative-functions-in-short-intervals/is-one-bounded.md)
- [Multiplicative arithmetic functions](../../arithmetic-functions/multiplicative-functions/completely-multiplicative-functions/is-multiplicative.md)
- [Pretentious distance between $1$-bounded multiplicative functions](pretentious-distance-multiplicative.md)

## Expansion

Break the proof into: (1) relating $\sum_{n \le x} f(n) \log n$ via the identity $f(n)\log n = \sum_{d \mid n} f(d) (f \cdot \Lambda)(n/d)$ (for completely multiplicative $f$) to a contour integral of $-F'(s) = \sum_{n \ge 1} f(n)\Lambda(n) n^{-s} \cdot F(s)$ on the line $\sigma = 1 + 1/\log x$, where $F(s) = \prod_{p \le x}(1 + f(p)p^{-s} + \cdots)$; (2) applying Cauchy–Schwarz and Parseval's identity on vertical strips to bound $\int_{-T}^T |F'(1 + 1/\log x + it)|^2 |s|^{-2}\,dt$ and $\int_{-T}^T |F(1 + 1/\log x + it)|^2 |s|^{-2}\,dt$ in terms of $L(x, T) = \frac{1}{\log x}\max_{|t| \le 2T} |F(1 + it)|$ (Granville–Soundararajan Theorem 1; Montgomery–Vaughan Theorem 1); (3) proving the Euler-product upper bound $L(x, T) \ll e^{-M(f; x, T)}$ via Mertens' estimate; and (4) extending from completely multiplicative to general $1$-bounded multiplicative functions by factoring $f = g * h$ with $g$ completely multiplicative and $\sum |h(n)|/n < \infty$.

## Sources

- G. Halász, *On the distribution of additive and the mean values of multiplicative arithmetic functions*, Studia Sci. Math. Hungar. 6 (1971), 211–233.
- A. Granville and K. Soundararajan, *Decay of mean values of multiplicative functions*, [Canad. J. Math. 55 (2003), no. 6, 1191–1230](https://doi.org/10.4153/CJM-2003-047-9), Theorem 1 and Corollary 1.
- G. Tenenbaum, [*Introduction to Analytic and Probabilistic Number Theory*](https://doi.org/10.1090/gsm/163), 3rd ed., AMS Graduate Studies in Mathematics 163 (2015), Chapter III.4, Theorem 4.5.
