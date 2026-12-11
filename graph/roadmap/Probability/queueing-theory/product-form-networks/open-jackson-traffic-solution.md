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

- [Powers of the internal routing matrix of an open Jackson network tend to zero](open-jackson-routing-powers-tend-to-zero.md): absorption at the exterior.
- [Powers of a matrix tend to zero exactly when its spectral radius is less than one](../../../Analysis/numerical-analysis/stationary-iterative-methods/matrix-powers-tend-to-zero.md): the spectral-radius bound for $P$, viewed as a complex matrix.
- [Invertibility of $I-K$ when the spectral radius is below one](../../../LinearAlgebra/special-matrices/m-matrices-and-hurwitz-stability/nonsingular-m-matrices/is-unit-one-sub-of-spectral-radius-lt-on.md): the invertibility of $I-P$, which makes the solution unique.
- [Neumann series under a spectral radius below one](../../../LinearAlgebra/special-matrices/m-matrices-and-hurwitz-stability/has-sum-pow-of-spectral-radius-lt-one.md)
- [Entrywise nonnegativity of the inverse in the Neumann series](../../../LinearAlgebra/special-matrices/m-matrices-and-hurwitz-stability/nonsingular-m-matrices/inv-one-sub-nonneg.md): the sign of the inverse in the traffic formula.

## Sources

- H. Daduna, [*Stochastic Networks with Product Form Equilibrium*](https://doi.org/10.1016/S0169-7161(01)19013-9), *Handbook of Statistics* 19 (2001), Definition 2.5, p. 313, and Theorem 2.6, p. 314, equation (2): the routing hypothesis and unique traffic solution.
- L. Breuer and D. Baum, [*An Introduction to Queueing Theory and Matrix-Analytic Methods*](https://doi.org/10.1007/1-4020-3631-0_5), Springer (2005), Chapter 5, §2, pp. 81–82, equation (5.10) and the proof of Lemma 5.11: the inverse and Neumann series for the transient routing block.
- C. M. Grinstead and J. L. Snell, *Introduction to Probability*, AMS (1997), [authors' free Dartmouth PDF, May 17, 2003 version](https://chance.dartmouth.edu/teaching_aids/books_articles/probabilityccc_book/book-5-17-03.pdf), §11.2, Theorem 11.3, p. 417, for almost-sure absorption in a finite absorbing chain; Theorem 11.4, p. 418, for the inverse and series of the transient block and the identification of its fundamental-matrix entries as expected visit counts.
- F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley (1979), [author's scanned copy](https://www.statslab.cam.ac.uk/~frank/BOOKS/book/whole.pdf), §2.4, pp. 48–49: the transition rates (2.8), the conditions that an individual can reach every colony from outside and leave the system from every colony, and the statement that equations (2.9) have a unique solution, which is positive (Exercise 2.4.1). A single-server queue at colony $j$ has $\phi_j(n)=\phi_j$ for $n>0$ (p. 49). Scaling $\phi_j$ so that $\mu_j+\sum_k\lambda_{jk}=1$, as the text allows, makes Kelly's $\lambda_{jk}$, $\mu_j$ and $\nu_j$ the routing probabilities, exit probabilities and external arrival rates here, and (2.9) the traffic equations, with $\alpha=\Lambda$.
- R. Durrett, *Essentials of Stochastic Processes*, 2nd ed., Springer (2012), [author's almost final version of December 2011](https://services.math.duke.edu/~rtd/EOSP/EOSP2E.pdf), §4.6, Example 4.28, p. 147, equations (4.29)–(4.31): under the assumption that a customer entering at any station can leave the system, the equations $r=\lambda+rp$ are solved as $r=\lambda(I-p)^{-1}=\sum_{n\ge0}\lambda p^n$.
