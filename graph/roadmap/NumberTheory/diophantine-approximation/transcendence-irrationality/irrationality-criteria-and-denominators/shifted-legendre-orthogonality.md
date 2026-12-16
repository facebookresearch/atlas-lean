# Orthogonality and $L^2$-norm of shifted Legendre polynomials

For every natural number $n$ and every real polynomial $Q \in \mathbb{R}[X]$ of degree strictly less than $n$, the $n$-th shifted Legendre polynomial $P_n$ satisfies

$$
\int_0^1 P_n(x)\, Q(x)\, dx = 0,
$$

and its squared $L^2([0, 1])$-norm is

$$
\int_0^1 P_n(x)^2\, dx = \frac{1}{2n + 1}.
$$

In particular, $\int_0^1 P_m(x)\, P_n(x)\, dx = \frac{\delta_{m,n}}{2n+1}$ for all $m, n \in \mathbb{N}$. At $n = 0$, the first condition holds vacuously (only $Q = 0$ has degree $< 0$) and the second gives $\int_0^1 1\,dx = 1$.

## Expansion

Statement prerequisites:

- [Shifted Legendre polynomials](shifted-legendre-polynomials.md)

Proof prerequisites:

- [Shifted Legendre polynomials](shifted-legendre-polynomials.md)

## Sources

- F. Beukers, [*A note on the irrationality of $\zeta(2)$ and $\zeta(3)$*](https://doi.org/10.1112/blms/11.3.268), *Bulletin of the London Mathematical Society* 11 (1979), no. 3, pp. 268–272, p. 269.
- G. Szegő, *Orthogonal Polynomials*, 4th ed., American Mathematical Society Colloquium Publications 23, 1975, §4.3, equation (4.3.3).
