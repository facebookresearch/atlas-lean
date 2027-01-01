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

- [Finiteness property of a matrix family](finiteness-property-of-a-matrix-family.md), for the product inequality, not the existence of a maximizing product
- [Spectral radius of a rank-one matrix](../spectral-radius-vec-mul-vec.md)
- [Uniform product bound with a rank-one factor](uniform-product-bound-with-a-rank-one-factor.md)

## Expansion

Apply the product inequality to $AB^{m-1}$ after viewing the real entries as complex numbers to compute its spectral radius. Combine the uniform estimate with the bound for words containing only $B$, then take roots and let $r$ decrease to the displayed maximum. Include the case where this maximum is zero.

## Sources

- The formula is derived here. [Joint spectral radius of a finite matrix family](joint-spectral-radius-of-a-finite-matrix-family.md) supplies the norm-limit convention.
