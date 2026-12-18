# Vertical tile compatibility along the fluted grid map

Fix a tiling system $(C,H,V)$. Let $A$ be a nonempty set partitioned by the address classes $c_{i,j},d_{i,j}$ for integers $0\le i,j\le5$, and let $\tau:A\to C$ assign a tile to each element. Write $[k]_6$ for the remainder of an integer $k$ in $\{0,\ldots,5\}$, and let $R\subseteq A\times A$ be a binary relation. Suppose the following hold for all $a,b\in A$ with $aRb$ and all integers $0\le i,j\le5$:

- If $a\in c_{i,j}\cup d_{i,j}$ and $b\in c_{i,[j+1]_6}$, then $(\tau(a),\tau(b))\in V$.
- If $i$ is even, $a\in d_{i,j}$ and $b\in d_{i,[j+1]_6}$, then $(\tau(a),\tau(b))\in V$.
- If $i$ is odd, $a\in d_{i,j}$ and $b\in d_{i,[j-1]_6}$, then $(\tau(b),\tau(a))\in V$.

Let $\iota:\mathbb N^2\to A$ send $(X,Y)$ to $c_{[X]_6,[Y]_6}$ when $Y>X$ and to $d_{[X]_6,[Y]_6}$ otherwise, meaning that its image belongs to the indicated class. For every $X,Y\in\mathbb N$, put $a=\iota(X,Y)$ and $b=\iota(X,Y+1)$. Assume $aRb$ when $Y+1>X$ or $X$ is even, and $bRa$ otherwise. Then the assignment $f(X,Y)=\tau(\iota(X,Y))$ satisfies the vertical constraint $(f(X,Y),f(X,Y+1))\in V$ for every $X,Y\in\mathbb N$.

## Depends on

- [Tiling a quadrant or rectangle](quadrant-or-rectangle-tiling.md)

## Proof depends on

None.

## Sources

- I. Pratt-Hartmann and L. Tendera, "The fluted fragment with transitive relations", Annals of Pure and Applied Logic 173(1), 2022, article 103042, doi:10.1016/j.apal.2021.103042; arXiv:2006.11169v1, Section 4.2, p. 33 for the address convention and p. 44, equations (63)–(65) and the vertical check immediately preceding Theorem 29.
