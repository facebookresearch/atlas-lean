# Unique traffic solution for an open Jackson network

For an open Jackson network, the traffic equations have exactly one solution $\Lambda$ among real row vectors of length $N$. This solution is coordinatewise nonnegative. With $I$ the $N\times N$ identity, the solution is

$$
\Lambda=\lambda(I-P)^{-1}=\lambda\sum_{k=0}^\infty P^k,
$$

where the matrix series converges entrywise and starts with $P^0=I$.

## Depends on

- [Open Jackson network with single servers](open-jackson-network.md): the model and its irreducible extended routing matrix.
- [Traffic equations for an open Jackson network](open-jackson-traffic-equations.md)

## Proof depends on

- [Absorption is certain when every state reaches the absorbing set](../../markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/absorption-probabilities-of-finite-markov-chains/sum-lim-under-pow-apply-eq-one.md): use the routing chain with the exterior made absorbing.
- [Invertibility of $I-K$ when the spectral radius is below one](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/m-matrices-and-inverse-positive-matrices/m-matrices-and-hurwitz-stability/nonsingular-m-matrices/is-unit-one-sub-of-spectral-radius-lt-on.md)
- [Neumann series under a spectral radius below one](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/m-matrices-and-inverse-positive-matrices/m-matrices-and-hurwitz-stability/has-sum-pow-of-spectral-radius-lt-one.md)
- [Entrywise nonnegativity of the inverse in the Neumann series](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/m-matrices-and-inverse-positive-matrices/m-matrices-and-hurwitz-stability/nonsingular-m-matrices/inv-one-sub-nonneg.md): the sign of the inverse in the traffic formula.

## Expansion

Link the passage from absorption at the exterior to the spectral-radius bound for the internal routing block, and the passage from invertibility to uniqueness among real row vectors. Record how nonnegativity of the inverse and of the external arrival rates supplies the sign of the traffic vector.

## Sources

- H. Daduna, [*Stochastic Networks with Product Form Equilibrium*](https://doi.org/10.1016/S0169-7161(01)19013-9), *Handbook of Statistics* 19 (2001), Definition 2.5, p. 313, and Theorem 2.6, p. 314, equation (2): the routing hypothesis and unique traffic solution.
- L. Breuer and D. Baum, [*An Introduction to Queueing Theory and Matrix-Analytic Methods*](https://doi.org/10.1007/1-4020-3631-0_5), Springer (2005), Chapter 5, §2, pp. 81–82, equation (5.10) and the proof of Lemma 5.11: the inverse and Neumann series for the transient routing block.
- C. M. Grinstead and J. L. Snell, *Introduction to Probability*, AMS (1997), [authors' free Dartmouth PDF, May 17, 2003 version](https://chance.dartmouth.edu/teaching_aids/books_articles/probabilityccc_book/book-5-17-03.pdf), §11.2, Theorem 11.3, p. 417, for almost-sure absorption in a finite absorbing chain; Theorem 11.4, p. 418, for the inverse and series of the transient block and the identification of its fundamental-matrix entries as expected visit counts.
