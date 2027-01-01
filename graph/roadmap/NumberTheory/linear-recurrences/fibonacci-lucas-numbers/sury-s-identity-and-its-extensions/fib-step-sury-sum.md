# Step extension of Sury's identity for Fibonacci numbers

Let $F_n$ and $L_n$ be the
Fibonacci and Lucas numbers at integer indices. For all natural numbers $j$ and $n$,

$$L_j^{n+1} F_{j(n-1)} + (-1)^{j(n+1)} F_{2j} = \sum_{i=0}^{n} (-1)^{j(n+i)} L_j^i F_{ji}.$$

When $n = 0$ the index $j(n-1) = -j$ is zero for $j = 0$ and negative for $j > 0$; the signed-index identity $F_{-j} = (-1)^{j+1} F_j$ holds in both cases.

## Sources

- Gregory Dresden and Xiaoya Gao, "Further Extensions of Sury's Identity", Journal of Integer Sequences 29 (2026), Article 26.3.2, Theorem 3.

The source assumes $j \ge 1$; the case $j = 0$ is derived here.
