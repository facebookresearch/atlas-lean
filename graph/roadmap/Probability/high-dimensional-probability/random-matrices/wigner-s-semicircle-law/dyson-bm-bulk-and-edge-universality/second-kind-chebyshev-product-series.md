# Bilinear generating function for second-kind Chebyshev polynomials

Let $U_n$ be the real Chebyshev polynomials of the second kind, normalized by $U_0(u)=1$ and $U_1(u)=2u$. For real $|r|<1$ and $u,v\in[-1,1]$,

$$
\sum_{n=0}^\infty r^n U_n(u)U_n(v)
=\frac{1-r^2}{(1-r^2)^2-4r(1+r^2)uv+4r^2(u^2+v^2)}.
$$

For every $0\le R<1$ the series converges absolutely and uniformly for $|r|\le R$ and $(u,v)\in[-1,1]^2$, including the four corners. The term at $n=0$ is $1$ also for $r=0$.

## Depends on

- [Definition of the Chebyshev polynomials of the second kind](../../../../../Algebra/orthogonal-polynomials/chebyshev-polynomials-of-the-second-kind/chebyshev-u.md)

## Proof depends on

- [Evaluation at the mean of a reciprocal pair](../../../../../Algebra/orthogonal-polynomials/chebyshev-polynomials-of-the-second-kind/chebyshev-u-reciprocal-pair.md)
- [Complex geometric series on closed subdiscs](../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/uniform-convergence-of-the-complex-geometric-series.md)

## Expansion

Check the source for the kernel normalization. Treat the endpoints by a uniform bound rather than dividing by a vanishing sine.

## Sources

- P. Bourgade, L. Erdős, H.-T. Yau, and J. Yin, *Fixed energy universality for generalized Wigner matrices*, Comm. Pure Appl. Math. 69 (2016), no. 10, 1815–1881, DOI 10.1002/cpa.21624. The identity here is derived from the linked polynomial conventions.
