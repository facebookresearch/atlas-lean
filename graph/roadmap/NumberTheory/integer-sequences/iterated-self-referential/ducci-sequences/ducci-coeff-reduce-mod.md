# Reduction of Ducci coefficients modulo $p$

For natural numbers $N$, $r$ and $s \ge 1$ write
$a^{(N)}_{r,s} = \sum_{0 \le j \le r,\ j \bmod N = (s - 1) \bmod N} \binom{r}{j}$ for the Ducci
coefficients of length $N$ (with $j \bmod 0 = j$, so for $N = 0$ the condition is $j = s - 1$).
Let $p$ be a prime, let $k$, $n_1$, $c$ and $b$ be natural numbers, and let $n = p^k n_1$. Then
$a^{(n)}_{c p^k,\, b p^k + 1} \equiv a^{(n_1)}_{c,\, b + 1} \pmod{p}$.

## Sources

- Mark L. Lewis and Shannon M. Tefft, *The Maximum Length for Ducci Sequences on $\mathbb{Z}_m^n$ when $n$ is Even*, arXiv:2410.18204v1, Lemma 7. The source states the lemma for $n_1 > 1$, $c \ge 1$ and $0 \le b < n_1$; the general case is derived here.
