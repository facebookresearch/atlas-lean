# Halász's mean-value theorem for $1$-bounded multiplicative functions

Let $f$ be a complex-valued arithmetic function with $f(1)=1$, $f(mn)=f(m)f(n)$ for coprime positive integers $m,n$, and $|f(n)|\le 1$ for every $n\ge 1$. For $t\in\mathbb R$ write $u^{it}=\exp(it\log u)$ for $u>0$, with $\log$ the natural logarithm. The squared pretentious distance to the twist $n\mapsto n^{it}$ is

$$
\mathbb D(f,n^{it};\infty)^2=\sum_p\frac{1-\operatorname{Re}(f(p)p^{-it})}{p},
$$

where $p$ runs over primes and the sum may be infinite. In the means below, $x$ is real and the sum is over positive integers $n\le x$.

**Vanishing mean.** If the series diverges for every real $t$, then

$$
\lim_{x\to\infty}\frac1x\sum_{n\le x}f(n)=0.
$$

**Euler-product asymptotic.** If the series converges for some real $t_0$, then $t_0$ is unique and, as $x\to\infty$,

$$
\frac{1}{x} \sum_{n \le x} f(n) = \frac{x^{it_0}}{1 + it_0} \prod_{p \le x} \left[\left(1 - \frac{1}{p}\right)\left(1 + \sum_{k=1}^{\infty} \frac{f(p^k)}{p^{k(1 + it_0)}}\right)\right] + o(1).
$$

## Remarks

The source's claims beyond the statement above.

For real-valued $f$, the series can converge only at $t=0$. Whether or not it converges there, Wirsing's theorem gives the mean as a limit of finite products, possibly zero:

$$
\lim_{x\to\infty}\frac1x\sum_{n\le x}f(n)
=\lim_{x\to\infty}\prod_{p\le x}\left[\left(1-\frac1p\right)\sum_{k=0}^\infty\frac{f(p^k)}{p^k}\right].
$$

## Depends on

- [Arithmetic functions on the positive integers](../../arithmetic-functions/multiplicative-functions/arithmetic-function.md)
- [1-bounded function](../../arithmetic-functions/multiplicative-functions/mean-values-and-correlations/multiplicative-functions-in-short-intervals/is-one-bounded.md)
- [Pretentious distance between $1$-bounded multiplicative functions](pretentious-distance-multiplicative.md)

## Proof depends on

- [Finite weighted triangle inequality for pretentious distances](finite-weighted-triangle-inequality-for-pretentious-distances.md)
- [Uniform separation of Archimedean twists at primes](uniform-separation-of-archimedean-twists.md)
- [Wintner's mean-value theorem](../../arithmetic-functions/multiplicative-functions/mean-values-and-correlations/wintner-s-mean-value-theorem/wintner-mean-value.md)
- [Quantitative Halász–Granville–Soundararajan upper bound for multiplicative sums](halasz-quantitative-upper-bound.md)

## Expansion

- Uniform divergence of the distance series on compact frequency intervals under pointwise divergence for all real $t$.
- The Euler-product mean of the multiplicative truncation of $g(n)=f(n)n^{-it_0}$ that retains $g(p^k)$ for $p\le y$ and takes value $1$ on powers of larger primes, for fixed $y\ge 2$.
- A vanishing mean absolute difference over $1\le n\le x$ between $\prod_{p^k\parallel n,\ p>y,\ k\ge1}g(p^k)$ and $\exp(\sum_{y<p\le x}(g(p)-1)/p)$ in the limit $y\to\infty$ of the upper limit as $x\to\infty$, where $p^k\parallel n$ denotes exact divisibility.
- Slow variation of the truncated Euler product under $x\mapsto \lambda x$ for each fixed $\lambda>0$, in the sense of an additive $o(1)$ difference.

## Sources

- G. Halász, *Über die Mittelwerte multiplikativer zahlentheoretischer Funktionen*, [Acta Math. Acad. Sci. Hungar. 19 (1968), 365–403](https://doi.org/10.1007/BF01894515), Satz 1.
- H. L. Montgomery and R. C. Vaughan, [*Multiplicative Number Theory I: Classical Theory*](https://doi.org/10.1017/CBO9780511618314), Cambridge University Press (2007), Corollary 6.3, p. 190.
- G. Tenenbaum, [*Introduction to Analytic and Probabilistic Number Theory*](https://doi.org/10.1090/gsm/163), 3rd ed., AMS Graduate Studies in Mathematics 163 (2015), Chapter III.4, Theorem 4.3.
