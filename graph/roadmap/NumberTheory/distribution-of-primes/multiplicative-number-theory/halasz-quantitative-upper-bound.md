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
- [Granville–Soundararajan mean-value bound from an Euler-product maximum](halasz-euler-product-maximum-bound.md)

## Expansion


Start with the [logarithmic averaging bound](halasz-logarithmic-averaging-bound.md) of Lemma 2.1, (2.1), p. 1201. [Proposition 1](halasz-weighted-strip-bound.md), p. 1197, bounds the mean by a weighted integral of Euler-product maxima, and the [Dirichlet-series strip comparison](halasz-dirichlet-series-strip-comparison.md) of Lemma 2.2, (2.5), pp. 1203–1204, relates those maxima to the boundary line $\operatorname{Re}s=1$. The resulting [bound in terms of the boundary maximum](halasz-euler-product-maximum-bound.md) is Theorem 1, p. 1192. To complete the proof, isolate the weighted mean-square estimate used in Proposition 1, the integral estimate leading to Theorem 1, and the Euler-product comparison with $e^{-M}$ used in Corollary 1, p. 1193, including the contribution of higher prime powers for a general multiplicative function.

## Sources

- G. Halász, *On the distribution of additive and the mean values of multiplicative arithmetic functions*, Studia Sci. Math. Hungar. 6 (1971), 211–233.
- A. Granville and K. Soundararajan, *Decay of mean values of multiplicative functions*, [Canad. J. Math. 55 (2003), no. 6, 1191–1230](https://doi.org/10.4153/CJM-2003-047-9), Theorem 1 and Corollary 1.
- G. Tenenbaum, [*Introduction to Analytic and Probabilistic Number Theory*](https://doi.org/10.1090/gsm/163), 3rd ed., AMS Graduate Studies in Mathematics 163 (2015), Chapter III.4, Theorem 4.5.
