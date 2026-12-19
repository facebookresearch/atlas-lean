# Exponential bounds on the DPSS eigenvalue tails

**Corollary (Karnik–Romberg–Davenport, Corollary 1, first term of each minimum).** Let $N\ge 1$ be an integer and $0<W<1/2$ the half-bandwidth. Write $\lambda_0\ge\cdots\ge\lambda_{N-1}$ for the eigenvalues of the prolate matrix $T(N,W)$. Set $a_N=(2/\pi^2)\log(4N)$, where $\log$ is the natural logarithm.

For integers $0\le k\le\lfloor 2NW\rfloor-1$, the deficit from $1$ satisfies

$$
1-\lambda_k\le 8\exp\!\left(-\frac{\lfloor 2NW\rfloor-k-2}{a_N}\right).
$$

For integers $\lceil 2NW\rceil\le k\le N-1$, the eigenvalue satisfies

$$
\lambda_k\le 8\exp\!\left(-\frac{k-\lceil 2NW\rceil-1}{a_N}\right).
$$

## Depends on

- [Slepian discrete prolate spheroidal sequences (DPSS)](discrete-prolate-spheroidal-sequences.md)

## Proof depends on

- [Finite-sample bound for the DPSS transition count](dpss-finite-sample-transition-count.md)

## Sources

- S. Karnik, J. Romberg and M. A. Davenport, “Improved bounds for the eigenvalues of prolate spheroidal wave functions and discrete prolate spheroidal sequences,” *Applied and Computational Harmonic Analysis* 55 (2021), 97–128, [doi:10.1016/j.acha.2021.04.005](https://doi.org/10.1016/j.acha.2021.04.005), Section 3.3, Corollary 1, first term of each minimum ([arXiv:2006.00427v2, p. 8](https://arxiv.org/pdf/2006.00427v2#page=8)).
