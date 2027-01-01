# Granville–Soundararajan mean-value bound from an Euler-product maximum

**Theorem (Granville–Soundararajan, Theorem 1).** Let $f$ be a complex-valued multiplicative function on the positive integers with $|f(n)|\le 1$ for every $n$. For real $x\ge 3$ and $T\ge 1$, put

$$
F_x(s)=\prod_{p\le x}\left(1+\sum_{k=1}^{\infty}f(p^k)p^{-ks}\right)\qquad (\operatorname{Re}s>0),\qquad L=\frac{1}{\log x}\max_{|t|\le 2T}|F_x(1+it)|,
$$

where $p$ runs over primes and $t$ is real. With $\gamma$ denoting the Euler–Mascheroni constant,

$$
\frac{1}{x}\left|\sum_{n\le x}f(n)\right|\le L\left(\log\frac{e^\gamma}{L}+\frac{12}{7}\right)+O\!\left(\frac{1}{T}+\frac{\log\log x}{\log x}\right),
$$

with an absolute implied constant.

## Depends on

- [1-bounded function](../../arithmetic-functions/multiplicative-functions/mean-values-and-correlations/multiplicative-functions-in-short-intervals/is-one-bounded.md)
- [Multiplicative arithmetic functions](../../arithmetic-functions/multiplicative-functions/completely-multiplicative-functions/is-multiplicative.md)

## Proof depends on

- [Granville–Soundararajan weighted strip bound for multiplicative means](halasz-weighted-strip-bound.md)
- [Boundary comparison for Dirichlet-series maxima](halasz-dirichlet-series-strip-comparison.md)

## Sources

- A. Granville and K. Soundararajan, [*Decay of mean values of multiplicative functions*](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/decay-of-mean-values-of-multiplicative-functions/9BE47DD2587F7A1078B1D9219B5B3F82), Canad. J. Math. 55 (2003), no. 6, 1191–1230, Theorem 1 and equation (1.3), p. 1192.
