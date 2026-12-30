# Integer zeros through differences of positive integers

Let $n\ge1$ and $f\in\mathbb Z[x_1,\dots,x_n]$, and let

$$
g(u_1,\dots,u_n,v_1,\dots,v_n)=f(u_1-v_1,\dots,u_n-v_n)\in\mathbb Z[u_1,\dots,u_n,v_1,\dots,v_n].
$$

Here $g$ is the polynomial that results from $f$ by the substitution and the expansion of all products, which can be computed. Its values are

$$
g(a_1,\dots,a_n,b_1,\dots,b_n)=f(a_1-b_1,\dots,a_n-b_n)\qquad\text{for all }a,b\in\mathbb Z^n.
$$

The following are equivalent:

1. $f$ has a zero in $\mathbb Z^n$;
2. $g$ has a zero whose $2n$ coordinates are positive integers;
3. $g$ has a zero whose $2n$ coordinates are nonnegative integers.

So a decision procedure for zeros in positive integers, or one for zeros in nonnegative integers, would decide [Hilbert's tenth problem over $\mathbb Z$](hilbert-s-tenth-problem-over-a-ring.md).

## Depends on

- [Hilbert's tenth problem over a ring](hilbert-s-tenth-problem-over-a-ring.md), for the case $A=R=\mathbb Z$

## Proof depends on

- [Algebra maps from a polynomial algebra are determined by the variables](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/algebra-maps-determined-by-the-variables.md), for the values of $g$

## Expansion

The proof writes an integer as a difference of two positive integers. The converse reduction, from nonnegative to integer unknowns, uses the theorem on sums of four squares and is not stated here. A source check looks for both reductions in the cited book.

## Sources

- Y. V. Matiyasevich, *Hilbert's Tenth Problem*, MIT Press, 1993, Chapter 1 (not read; unverified), for integer and natural unknowns, as background.

The proof is derived here.
