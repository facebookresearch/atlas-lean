# Splitting a Lévy process at its supremum at an independent exponential time

At an independent exponential time $\mathbf{e}_q$, the supremum $\overline{X}_{\mathbf{e}_q}$ of a real Lévy process is independent of its distance $\overline{X}_{\mathbf{e}_q} - X_{\mathbf{e}_q}$ from the supremum, and that distance has the law of $-\underline{X}_{\mathbf{e}_q}$.

Let $X = (X_t)_{t \ge 0}$ be a real-valued [Lévy process](levy-process-definition.md), write $\overline{X}_t = \sup_{0 \le s \le t} X_s$ and $\underline{X}_t = \inf_{0 \le s \le t} X_s$, and let $\mathbf{e}_q$ be an exponential random variable of rate $q > 0$, with density $q e^{-qx}$ on $(0, \infty)$, independent of $X$. Then:

1. $\overline{X}_{\mathbf{e}_q}$ and $\overline{X}_{\mathbf{e}_q} - X_{\mathbf{e}_q}$ are independent;
2. $\overline{X}_{\mathbf{e}_q} - X_{\mathbf{e}_q}$ has the same law as $-\underline{X}_{\mathbf{e}_q}$.

## Depends on

- [Lévy process and characteristic exponent](levy-process-definition.md)

## Proof depends on

This node is to be expanded; its proof is the work of the expansion.

## Expansion

A good expansion links the [duality of a Lévy process under time reversal](duality-of-levy-processes-under-time-reversal.md), for item 2, and pages for one of the two routes to item 1 in Bertoin, Chapter VI:

1. **Discrete skeleton:** the corresponding splitting at the maximum for random walks killed at an independent geometric time, proved through time reversal, and its passage to the limit along the dyadic skeletons $(X_{k 2^{-n}})_{k \ge 0}$ using the càdlàg paths.
2. **Ladder process:** the ladder-time and ladder-height bivariate subordinator of $X$.

## Sources

- A. Kuznetsov, *Wiener–Hopf factorization and distribution of extrema for a family of Lévy processes*, Ann. Appl. Probab. 20 (2010), 1801–1830, [DOI](https://doi.org/10.1214/09-AAP673), read in arXiv:1011.1790v1, Section 1, p. 2 (p. 1802 of the journal), which states both items with $S_\tau$ for $\overline{X}_{\mathbf{e}_q}$ and $I_\tau$ for $\underline{X}_{\mathbf{e}_q}$, citing the monographs of Bertoin, Doney, Kyprianou and Sato.
- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Section 2.1, paragraph "The Wiener–Hopf factorization", p. 14, for the splitting at the infimum of a general Lévy process: $X_{\mathbf{e}_q} - \underline{X}_{\mathbf{e}_q}$ and $-\underline{X}_{\mathbf{e}_q}$ are independent.
- J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics 121, Cambridge University Press (1996), [Cambridge University Press](https://www.cambridge.org/9780521646321), Chapter VI, Section 2, Theorem 5 (pp. 165–167).
- K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in Advanced Mathematics 68, Cambridge University Press (1999), [Cambridge University Press](https://www.cambridge.org/9780521553025), Chapter 9, Theorem 45.2 and Theorem 45.7.
