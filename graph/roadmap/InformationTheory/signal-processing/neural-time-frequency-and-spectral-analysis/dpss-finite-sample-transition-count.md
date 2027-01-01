# Finite-sample bound for the DPSS transition count

**Theorem (Karnik–Romberg–Davenport, Theorem 1).** Let $N\ge 1$ be an integer, let $0<W<1/2$ be the half-bandwidth, and let $\lambda_0,\ldots,\lambda_{N-1}$ be the eigenvalues of the prolate matrix $T(N,W)$. For every $0<\varepsilon<1/2$,

$$
\#\{k\in\{0,\ldots,N-1\}:\varepsilon<\lambda_k<1-\varepsilon\}
\le 2\left\lceil \frac{\log(4N)}{\pi^2}\log\!\left(\frac{4}{\varepsilon(1-\varepsilon)}\right)\right\rceil,
$$

where $\log$ is the natural logarithm.

In Section 4.3, the displacement of rank at most two of the truncated exterior sinc matrix yields a singular-value bound uniform in the truncation length. The exterior Gram limit and the singular-value counting lemma convert that estimate into the bound above.

## Depends on

- [Slepian discrete prolate spheroidal sequences (DPSS)](discrete-prolate-spheroidal-sequences.md)

## Proof depends on

- [Exterior sinc Gram limit for the DPSS prolate matrix](dpss-exterior-sinc-gram-limit.md)
- [DPSS transition count from a singular-value threshold](dpss-transition-count-from-singular-values.md)

## Sources

- S. Karnik, J. Romberg and M. A. Davenport, “Improved bounds for the eigenvalues of prolate spheroidal wave functions and discrete prolate spheroidal sequences,” *Applied and Computational Harmonic Analysis* 55 (2021), 97–128, [doi:10.1016/j.acha.2021.04.005](https://doi.org/10.1016/j.acha.2021.04.005), Section 3.3, Theorem 1, and Section 4.3, proof of Theorem 1 ([arXiv:2006.00427v2, pp. 8 and 11–13](https://arxiv.org/pdf/2006.00427v2#page=8)).
