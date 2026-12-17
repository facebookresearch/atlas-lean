# Deterministic lift of the real log maximum to height one over N

Let $A<B$ be real and let $\mu$ be a probability measure with density $\rho(s)=\pi^{-1}\sqrt{(s-A)(B-s)}\,r(s)$ on $[A,B]$ and zero outside, where $r$ is positive and continuous on $[A,B]$. Fix $0<\kappa<(B-A)/2$ and set $I=[A+\kappa,B-\kappa]$. For any positive integer $N$ and real particles $\lambda_1,\ldots,\lambda_N$, use the real part of the centered log-characteristic polynomial, namely

$$
\operatorname{Re} L_N(z)=\sum_{j=1}^N\log|z-\lambda_j|-N\int_A^B\log|z-s|\,d\mu(s).
$$

There is a constant $C>0$ depending only on $\rho$ such that, for every $N$ and every choice of particles,

$$
\sup_{E\in I\setminus\{\lambda_1,\ldots,\lambda_N\}}\operatorname{Re}L_N(E)\le \sup_{E\in I}\operatorname{Re}L_N(E+i/N)+C.
$$

## Depends on

- [Logarithm of the characteristic polynomial of a random matrix](../log-characteristic-polynomial-field.md)

## Proof depends on

None.

## Sources

- P. Bourgade, P. Lopatto, and O. Zeitouni, Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices, Geom. Funct. Anal. 35 (2025), 161–253, doi:10.1007/s00039-025-00701-5; arXiv:2312.13335v2, §3.1, equation (3.1) and the argument immediately preceding it.
