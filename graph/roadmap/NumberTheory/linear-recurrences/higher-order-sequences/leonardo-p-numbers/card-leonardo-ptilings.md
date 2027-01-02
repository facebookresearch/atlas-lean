# Counting Leonardo $p$-tilings

For all natural numbers $p$ and $n$ (at $p = 0$, no $p$-tile exists while squares and $0$-minos give two distinct length-$1$ tiles, yielding $2^n = \mathcal{L}_{0,n}$), let $K_{p,n}$ be
the set of linear tilings of an $n$-board by squares (length $1$), $p$-minos (length $p + 1$) and
at most one $p$-tile, which comes in one of $p$ colors, has length at least $p + 1$ and can only
be the initial piece. Then the number of tilings in $K_{p,n}$ equals the Leonardo $p$-number
$\mathcal{L}_{p,n}$, the generalized Leonardo $p$-number $\mathcal{L}_{p,k}(n)$ at $k = p$:
$\mathcal{L}_{p,n} = 1$ for $n \le p$ and
$\mathcal{L}_{p,n} = \mathcal{L}_{p,n-1} + \mathcal{L}_{p,n-p-1} + p$ for $n > p$.

## Sources

- Amine Belkhir and Elif Tan, *Combinatorial Insights into Leonardo $p$-Numbers and Lucas-Leonardo $p$-Numbers*, INTEGERS 25 (2025), Article A57, Proposition 1.

The source assumes $p \ge 1$; the case $p = 0$ is derived here.
