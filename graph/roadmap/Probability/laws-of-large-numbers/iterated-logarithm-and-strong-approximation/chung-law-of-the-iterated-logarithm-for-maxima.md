# Chung's law of the iterated logarithm for maxima

Chung's law of the iterated logarithm: the running maximum of |S_k| up to n, scaled by sqrt(n / log log n), has almost sure liminf pi over the square root of eight.

**Theorem (Chung).** Let $X_1,X_2,\dots$ be independent identically distributed with $EX_1=0$, $EX_1^2=1$ and $E|X_1|^3<\infty$, and let $S_k=X_1+\dots+X_k$. Then

$$
\liminf_{n\to\infty}\ \Big(\frac{\log\log n}{n}\Big)^{1/2}\max_{1\le k\le n}|S_k|=\frac{\pi}{\sqrt8}\quad\text{almost surely}.
$$

(The third-moment hypothesis was later weakened to finite variance by Jain and Pruitt.)

## Expansion

The key estimate is the small-ball probability $P(\max_{k\le n}|S_k|\le x\sqrt n)\approx\frac4\pi e^{-\pi^2/(8x^2)}$, uniformly for $x$ down to order $(\log\log n)^{-1/2}$; for Brownian motion it follows from the eigenfunction expansion of the exit time of an interval, and for random walks it follows from a Berry-Esseen-type invariance estimate (where the third moment is used). Borel-Cantelli arguments along geometric subsequences then give the two bounds. Pages needed: the Brownian small-ball expansion and a quantitative invariance principle for maxima.

## Depends on

- [Law of the iterated logarithm](../law-of-the-iterated-logarithm/law-of-the-iterated-logarithm.md)
- [Donsker's invariance principle](../../central-limit-theorems/donsker-s-invariance-principle/donsker-invariance-principle.md)

## Proof depends on

- [Law of the iterated logarithm](../law-of-the-iterated-logarithm/law-of-the-iterated-logarithm.md)
- [Donsker's invariance principle](../../central-limit-theorems/donsker-s-invariance-principle/donsker-invariance-principle.md)
- [Berry–Esseen theorem](../../central-limit-theorems/berry-esseen-theorem/berry-esseen-bound/berry-esseen.md)

## Sources

- K. L. Chung, On the maximum partial sums of sequences of independent random variables, Transactions of the American Mathematical Society 64 (1948), 205-233, main theorem, <https://doi.org/10.1090/S0002-9947-1948-0026274-0>
