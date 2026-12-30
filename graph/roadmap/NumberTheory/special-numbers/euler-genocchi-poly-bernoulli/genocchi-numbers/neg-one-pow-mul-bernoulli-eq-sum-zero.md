# Bernoulli numbers via forward differences at $0$

Let $n$ and $r$ be natural numbers with $n \ge r + 1$ (so $n \ge 1$), let $B_n$ be the $n$-th Bernoulli number, let $S(a, b)$ denote the Stirling
numbers of the second kind and let $\Delta^k 0^m$ be the $k$-th forward difference of
$y \mapsto y^m$ at $0$. For $k \ge 1$ write
$d_k = \sum_{j=0}^{r} (-1)^{k+j+r+1} \, 2^{r-j} \, \frac{(k+j-1)!}{k!} \, S(r, j)$. Then
$(-1)^n B_n = \frac{n}{2^n - 1} \sum_{k=1}^{n-r} d_k \, \frac{\Delta^k 0^{n-r}}{2^{k+r}}$.

## Sources

- Schehrazade Zerroukhat and Laala Khaldi, *A Note on Explicit Formulas for Bernoulli and Genocchi Numbers*, Journal of Integer Sequences 28 (2025), Article 25.6.7, Corollary 2. The source assumes $r \ge 1$; the case $r = 0$ is derived here.
