# Iterated convolution of Fibonacci $m$-step and $(m+p)$-step numbers

Let $F^{(k)}_j$ be
the $j$-th Fibonacci $k$-step number: the sequence starts $F^{(k)}_0 = 0$, $F^{(k)}_1 = 1$, and each
later term is the sum of the $k$ terms before it (terms of negative index being $0$). For all natural numbers $m$, $p$ and $n$ (with $F^{(0)}_0 = 0$, $F^{(0)}_1 = 1$, and $F^{(0)}_j = 0$ for $j \ge 2$),

$$\sum_{k=0}^{p-1} \sum_{j=0}^{n-m-k} F^{(m)}_j \, F^{(m+p)}_{n-m-k-j} =
F^{(m+p)}_n - F^{(m)}_n,$$

where an inner sum whose upper limit $n - m - k$ is negative counts as $0$.

## Sources

- Robert Frontczak and Karol Gryszka, "General Convolution Sums Involving Fibonacci $m$-Step Numbers", Journal of Integer Sequences 27 (2024), Article 24.8.8, Theorem 3.

The source assumes $m \ge 1$ and $n \ge m$; the cases $m = 0$ and $n < m$ are derived here.
