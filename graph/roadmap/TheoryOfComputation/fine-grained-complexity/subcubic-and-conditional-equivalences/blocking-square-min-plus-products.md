# Blocking a square min-plus product into rectangular products

**Lemma (Williams, Section 1, p. 3).** Let $n$ be a positive integer. For any positive integer $m$, an $n\times m$ real matrix $X$ and an $m\times n$ real matrix $Y$, with entries $X_{ir}$ and $Y_{rj}$ indexed by $i,j\in\{1,\ldots,n\}$ and $r\in\{1,\ldots,m\}$, have min-plus product

$$
(X\star Y)_{ij}=\min_{1\le r\le m}(X_{ir}+Y_{rj}).
$$

Let $A=(A_{ik})$ and $B=(B_{kj})$ be $n\times n$ real matrices, with $i,j,k\in\{1,\ldots,n\}$. Let $d$ be a positive divisor of $n$ and partition the shared index set $\{1,\ldots,n\}$ into $n/d$ blocks of size $d$. For each block $I$, let $A_I$ consist of the columns of $A$ indexed by $I$ and $B_I$ of the rows of $B$ indexed by $I$, both taken in increasing index order. Then $A\star B$ is the entrywise minimum of the rectangular products $A_I\star B_I$ over all blocks $I$. Combining those products takes at most $n^2(n/d-1)$ comparisons.

For each entry $(i,j)$, the product $A_I\star B_I$ takes the minimum of $A_{ik}+B_{kj}$ over $k\in I$. The blocks partition the shared index set, so the minimum of the block minima is the minimum over all $k\in\{1,\ldots,n\}$. Finding the smallest of $n/d$ block minima uses $n/d-1$ comparisons per entry, and there are $n^2$ entries.

## Depends on

## Sources

- R. Williams, “Faster all-pairs shortest paths via circuit complexity,” *SIAM Journal on Computing* 47(5):1965–1985, 2018 (STOC 2014), [doi:10.1137/15M1024524](https://doi.org/10.1137/15M1024524). Section 1, p. 3 of [arXiv:1312.6680v2](https://arxiv.org/pdf/1312.6680), paragraph on extending the rectangular min-plus product to square matrices.
