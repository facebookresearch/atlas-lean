# Joint spectral radius with a rank-one generator

Let $B$ be a real $n\times n$ matrix with $n\ge 1$, and let $u,v$ be nonzero column vectors in $\mathbb R^n$. Set $A=uv^{\mathsf T}$. Write $\rho$ for the [joint spectral radius](joint-spectral-radius-of-a-finite-matrix-family.md), so $\rho(B)$ refers to the singleton family. Then

$$
\rho(A,B)=\max\left\{\rho(B),\ \sup_{m\ge 1}
\left|v^{\mathsf T}B^{m-1}u\right|^{1/m}\right\},
$$

where $m$ ranges over the positive integers and $B^0$ is the identity.

## Depends on

- [Joint spectral radius of a finite matrix family](joint-spectral-radius-of-a-finite-matrix-family.md)

## Proof depends on

None.

## Expansion

- The lower bound $\rho(A,B)\ge |\lambda|^{1/m}$ for every real eigenvalue $\lambda$ of a length-$m$ product of $A$ and $B$, with $m\ge 1$.
- For each real $r$ greater than the displayed maximum, a constant $C>0$ such that every length-$m$ product containing $A$ has Euclidean operator norm at most $Cr^m$ for all $m\ge 1$.

## Sources

- The formula is derived here. [Joint spectral radius of a finite matrix family](joint-spectral-radius-of-a-finite-matrix-family.md) supplies the norm-limit convention.
