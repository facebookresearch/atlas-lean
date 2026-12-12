# Strassen's functional law of the iterated logarithm

Almost surely, the rescaled random-walk paths S_{nt}/sqrt(2n log log n) form a relatively compact family in C[0,1] whose limit points are exactly Strassen's unit ball of the Cameron-Martin space.

**Theorem (Strassen).** Let $X_1,X_2,\dots$ be independent identically distributed with $EX_1=0$ and $EX_1^2=1$, $S_k=X_1+\dots+X_k$, and for $n\ge3$ let $\eta_n\in C[0,1]$ be the linear interpolation of the points $(k/n,\ S_k/\sqrt{2n\log\log n})$, $0\le k\le n$. Let

$$
K=\Big\{f\in C[0,1]:\ f(0)=0,\ f\ \text{absolutely continuous},\ \int_0^1 f'(t)^2\,dt\le1\Big\}.
$$

Then almost surely the sequence $(\eta_n)_{n\ge3}$ is relatively compact in $C[0,1]$ with the supremum norm, and its set of limit points equals $K$. In particular, for every continuous functional $\Psi:C[0,1]\to\mathbb{R}$, $\limsup_n\Psi(\eta_n)=\sup_{f\in K}\Psi(f)$ almost surely.

## Expansion

Strassen first proves the result for Brownian motion $W$, using Schilder-type large deviation estimates for $W(nt)/\sqrt{2n\log\log n}$ along geometric subsequences and the Borel-Cantelli lemmas; this also gives the a.s. equicontinuity of the rescaled Brownian paths with modulus controlled by $\sup_{f\in K}$ of the modulus of $f$, at most $\sqrt h$ at lag $h$. The Skorokhod embedding writes $S_k=W(T_k)$ with $T_k$ a sum of i.i.d. stopping-time increments of mean $1$, so $T_k/k\to1$ a.s. and hence $\max_{k\le n}|T_k-k|/n\to0$ a.s. Combining with the equicontinuity, $\max_{k\le n}|W(T_k)-W(k)|/\sqrt{n\log\log n}\to0$ a.s., and linear interpolation changes paths by at most one increment, which is $o(\sqrt{n\log\log n})$ a.s. Pages needed: the Brownian functional law, the Skorokhod embedding and compactness of $K$.

## Depends on

- [Law of the iterated logarithm](../law-of-the-iterated-logarithm/law-of-the-iterated-logarithm.md)
- [Donsker's invariance principle](../../central-limit-theorems/donsker-s-invariance-principle/donsker-invariance-principle.md)

## Proof depends on

- [Law of the iterated logarithm](../law-of-the-iterated-logarithm/law-of-the-iterated-logarithm.md)
- [Donsker's invariance principle](../../central-limit-theorems/donsker-s-invariance-principle/donsker-invariance-principle.md)
- [Schilder's theorem for small-noise Brownian motion](../../large-deviations/multiscale-ldp-and-importance-sampling/freidlin-wentzell-small-noise-ldp/schilder-theorem-for-small-noise-brownian-motion.md)

## Sources

- V. Strassen, An invariance principle for the law of the iterated logarithm, Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete 3 (1964), 211-226, main theorem, <https://doi.org/10.1007/BF00534910>
- A. Gut, Probability: A Graduate Course, 2nd ed., Springer Texts in Statistics, Springer (2013), Chapter 8 (The Law of the Iterated Logarithm), <https://doi.org/10.1007/978-1-4614-4708-5>
