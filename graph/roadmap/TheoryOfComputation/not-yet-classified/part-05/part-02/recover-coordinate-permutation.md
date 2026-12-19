# Learning a hidden renaming from separated singleton correlations

Let a real table $g$ on the uniform $n$-bit sign cube be obtained from a known table $f$ by
renaming coordinates by a permutation $\sigma$: $g(x)=f(x\circ\sigma^{-1})$. Approximate
each singleton Fourier coefficient of both tables with absolute error at most a real tolerance $e$.
If distinct singleton coefficients of $f$ differ by more than $4e$, then at every position
$i$ the estimate for $g$ lies within $2e$ of exactly one template estimate, at $\sigma(i)$.
In particular no other permutation matches every position within that tolerance. This
recovers the renaming, not just equivalence of the tables.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 1.30(a,d), p. 39, asks about permutation of coefficients and canonical forms with distinct singletons. Proposition 3.30, p. 80, estimates one Fourier coefficient of a sign function. The robust recovery criterion from separated estimates of real tables is proved here.
