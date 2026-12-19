# Halász's mean-value theorem for $1$-bounded multiplicative functions

A $1$-bounded multiplicative function $f$ has mean value $0$ if $\mathbb{D}(f, n^{it}; \infty) = \infty$ for all $t \in \mathbb{R}$, and otherwise oscillates asymptotically as $\frac{x^{it_0}}{1 + it_0}$ times the truncated Euler product at the unique $t_0$ where $\mathbb{D}(f, n^{it_0}; \infty) < \infty$.

Let $f \colon \mathbb{N} \to \mathbb{C}$ be a multiplicative function satisfying $|f(n)| \le 1$ for every $n \ge 1$.

1. **Non-pretentious case (vanishing mean value)**: If for every real number $t \in \mathbb{R}$ the series

$$
\sum_p \frac{1 - \operatorname{Re}\bigl(f(p) p^{-it}\bigr)}{p} = \infty,
$$

then $\lim_{x \to \infty} \frac{1}{x} \sum_{n \le x} f(n) = 0$.

2. **Pretentious case (asymptotic Euler-product formula)**: If there exists $t_0 \in \mathbb{R}$ (which is necessarily unique) such that $\sum_p \frac{1 - \operatorname{Re}(f(p) p^{-it_0})}{p} < \infty$, then as $x \to \infty$,

$$
\frac{1}{x} \sum_{n \le x} f(n) = \frac{x^{it_0}}{1 + it_0} \prod_{p \le x} \left(1 - \frac{1}{p}\right)\left(1 + \sum_{k=1}^{\infty} \frac{f(p^k)}{p^{k(1 + it_0)}}\right) + o(1).
$$

In particular, when $f$ is real-valued ($f(n) \in [-1, 1]$), no nonzero $t_0$ can yield convergence, so Halász's theorem immediately implies Wirsing's theorem that $\lim_{x \to \infty} \frac{1}{x}\sum_{n \le x} f(n)$ always exists and equals $\prod_p (1 - p^{-1})\sum_{k=0}^\infty f(p^k) p^{-k}$.

## Depends on

- [1-bounded function](../../arithmetic-functions/multiplicative-functions/mean-values-and-correlations/multiplicative-functions-in-short-intervals/is-one-bounded.md)
- [Multiplicative arithmetic functions](../../arithmetic-functions/multiplicative-functions/completely-multiplicative-functions/is-multiplicative.md)
- [Pretentious distance between $1$-bounded multiplicative functions](pretentious-distance-multiplicative.md)

## Proof depends on

- [Pretentious distance between $1$-bounded multiplicative functions](pretentious-distance-multiplicative.md)
- [Wintner's mean-value theorem](../../arithmetic-functions/multiplicative-functions/mean-values-and-correlations/wintner-s-mean-value-theorem/wintner-mean-value.md)
- [Quantitative Halász–Granville–Soundararajan upper bound for multiplicative sums](halasz-quantitative-upper-bound.md)

## Expansion

Break the proof into: (1) proving uniqueness of any $t_0 \in \mathbb{R}$ with $\mathbb{D}(f, n^{it_0}; \infty) < \infty$ via the pretentious triangle inequality and the Prime Number Theorem bound $\mathbb{D}(1, n^{it}; x)^2 = \log\log x + O_t(1)$ for $t \ne 0$; (2) deducing Case (1) directly from the quantitative Halász upper bound by letting $x \to \infty$ for each fixed $T \ge 1$ and then $T \to \infty$; and (3) proving Case (2) by factoring $f(n) n^{-it_0} = (h * 1)(n)$ on small primes via Wintner's mean-value theorem and controlling the large-prime oscillation factor $\prod_{y < p \le x} \exp\bigl(\frac{f(p)p^{-it_0} - 1}{p}\bigr)$ via partial summation and the quantitative bound applied to $f(n) n^{-it_0} - \Theta_y$.

## Sources

- G. Halász, *Über die Mittelwerte multiplikativer zahlentheoretischer Funktionen*, [Acta Math. Acad. Sci. Hungar. 19 (1968), 365–403](https://doi.org/10.1007/BF01894515), Satz 1.
- H. L. Montgomery and R. C. Vaughan, [*Multiplicative Number Theory I: Classical Theory*](https://doi.org/10.1017/CBO9780511618314), Cambridge University Press (2007), Corollary 6.3, p. 190.
- G. Tenenbaum, [*Introduction to Analytic and Probabilistic Number Theory*](https://doi.org/10.1090/gsm/163), 3rd ed., AMS Graduate Studies in Mathematics 163 (2015), Chapter III.4, Theorem 4.3.
