# Tiling a quadrant or rectangle

A tiling system is a triple $(C,H,V)$, where $C$ is a finite set of tiles and $H,V\subseteq C\times C$ give the allowed ordered pairs of horizontal and vertical neighbors, respectively. Let $D$ be either $\mathbb N^2$, with $0\in\mathbb N$, or $\{0,\ldots,m-1\}\times\{0,\ldots,n-1\}$ for positive integers $m,n$. A tiling of $D$ for this system is a function $f:D\to C$ such that $(f(i,j),f(i+1,j))\in H$ whenever both horizontal neighbors lie in $D$, and $(f(i,j),f(i,j+1))\in V$ whenever both vertical neighbors lie in $D$. Its initial tile is $f(0,0)$. If $D$ is a rectangle, its final tile is $f(m-1,n-1)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- I. Pratt-Hartmann and L. Tendera, "The fluted fragment with transitive relations", Annals of Pure and Applied Logic 173(1), 2022, article 103042, doi:10.1016/j.apal.2021.103042; arXiv:2006.11169v1, Section 4, p. 28, definitions preceding Proposition 22.
