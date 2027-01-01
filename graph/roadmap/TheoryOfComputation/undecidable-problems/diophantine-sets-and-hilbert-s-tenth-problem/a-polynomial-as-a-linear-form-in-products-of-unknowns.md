# A polynomial as a linear form in products of its unknowns

There is an algorithm that, given $m\ge1$ and a polynomial $g\in\mathbb Z[y_1,\dots,y_m]$, computes an integer $N\ge m$, a set $T$ of triples of integers and integers $c_0,\dots,c_N$ such that

- for each $k$ with $m<k\le N$ the set $T$ contains exactly one triple $(i,j,k)$, it satisfies $1\le i<k$ and $1\le j\le m$, and $T$ contains no other triples;
- for every commutative ring $R$ with $1$ and every $y\in R^m$ there is exactly one $z\in R^N$ with $z_i=y_i$ for $1\le i\le m$ and $z_k=z_iz_j$ for all $(i,j,k)\in T$, and it satisfies

    $$
    g(y_1,\dots,y_m)=c_0+c_1z_1+\dots+c_Nz_N .
    $$

Here $g(y_1,\dots,y_m)\in R$ is the usual value of $g$ at $y$, and the integers $c_0,\dots,c_N$ and the coefficients of $g$ stand for their images under the homomorphism $\mathbb Z\to R$. The algorithm depends only on $g$ and not on $R$.

Each $z_k$ is a product of at least one of the elements $y_1,\dots,y_m$. So for $R=\mathbb Z$ all $z_k$ are positive if all $y_i$ are, and nonnegative if all $y_i$ are.

## Depends on

- [Hilbert's tenth problem over a ring](hilbert-s-tenth-problem-over-a-ring.md), for polynomials as inputs of an algorithm

## Proof depends on

- [Total degree of a multivariate polynomial](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/total-degree-by-exponent-sums.md), for the finitely many monomials of $g$ and their degrees
- [Algebra maps from a polynomial algebra are determined by the variables](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/algebra-maps-determined-by-the-variables.md), for the evaluation $\mathbb Z[y_1,\dots,y_m]\to R$ at a point of $R^m$

## Expansion

The proof takes all beginnings of the monomials of $g$, written as products of unknowns in a fixed order, as the new unknowns. A source check looks for the reduction of the degree by new unknowns in the cited book.

## Sources

- Y. V. Matiyasevich, *Hilbert's Tenth Problem*, MIT Press, 1993, Chapter 1 (not read; unverified), for the replacement of one equation by a system of equations of small degree, as background.

The statement in this form and its proof are derived here.
