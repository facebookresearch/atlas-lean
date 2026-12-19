# Granville–Soundararajan weighted strip bound for multiplicative means

**Proposition (Granville–Soundararajan, Proposition 1).** Let $f$ be a complex-valued multiplicative function on the positive integers with $|f(n)|\le 1$ for every $n$. For real $x\ge 3$ and complex $s$ with $\operatorname{Re}s>0$, define

$$
F_x(s)=\prod_{p\le x}\left(1+\sum_{k=1}^{\infty}f(p^k)p^{-ks}\right),
$$

where the product is over primes. For every real $T\ge 1$,

$$
\frac{1}{x}\left|\sum_{n\le x} f(n)\right|\le \frac{2}{\log x}\int_0^1\frac{1-x^{-2\alpha}}{2\alpha}\max_{|t|\le T}|F_x(1+\alpha+it)|\,d\alpha+O\!\left(\frac{1}{T}+\frac{\log\log x}{\log x}\right).
$$

The maximum is over real $t$, the weight at $\alpha=0$ is interpreted by continuity, and the implied constant is absolute.

## Depends on

- [1-bounded function](../../arithmetic-functions/multiplicative-functions/mean-values-and-correlations/multiplicative-functions-in-short-intervals/is-one-bounded.md)
- [Multiplicative arithmetic functions](../../arithmetic-functions/multiplicative-functions/completely-multiplicative-functions/is-multiplicative.md)

## Proof depends on

- [Logarithmic averaging bound for multiplicative summatory functions](halasz-logarithmic-averaging-bound.md)

## Sources

- A. Granville and K. Soundararajan, [*Decay of mean values of multiplicative functions*](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/decay-of-mean-values-of-multiplicative-functions/9BE47DD2587F7A1078B1D9219B5B3F82), Canad. J. Math. 55 (2003), no. 6, 1191–1230, Theorem 1, p. 1192, for the Euler product, and Proposition 1, p. 1197, for the bound.
