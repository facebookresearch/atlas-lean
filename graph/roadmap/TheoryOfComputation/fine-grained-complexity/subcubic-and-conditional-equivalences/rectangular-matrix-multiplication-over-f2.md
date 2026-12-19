# Fast rectangular matrix multiplication over $\mathbb{F}_2$ at inner dimension $n^{1/10}$

**Theorem (Coppersmith's method, as used by Williams, Section 1, p. 3 and footnote 5).** There exist constants $C,c>0$ and an algorithm such that, for every integer $n\ge 2$ and $m=\lfloor n^{1/10}\rfloor$, the algorithm computes the ordinary matrix product of an $n\times m$ matrix and an $m\times n$ matrix over the two-element field $\mathbb{F}_2$ using at most $C n^2(\log_2 n)^c$ arithmetic operations (additions and multiplications) in $\mathbb{F}_2$.

The bound is for ordinary matrix multiplication over a field, not min-plus multiplication. Williams distinguishes Coppersmith's rank bound from the algorithmic implementation of that bound.

## Depends on

## Sources

- R. Williams, “Faster all-pairs shortest paths via circuit complexity,” *SIAM Journal on Computing* 47(5):1965–1985, 2018 (STOC 2014), [doi:10.1137/15M1024524](https://doi.org/10.1137/15M1024524). Section 1, p. 3 and footnote 5 of [arXiv:1312.6680v2](https://arxiv.org/pdf/1312.6680).
