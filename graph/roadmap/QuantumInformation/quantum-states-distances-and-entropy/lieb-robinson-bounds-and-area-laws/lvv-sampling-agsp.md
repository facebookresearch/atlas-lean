# LVV sampling approximate ground-state projector

Let $n,d\ge 2$ be integers and $H=\sum_{j=1}^{n-1}H_j$ act on $(\mathbb C^d)^{\otimes n}$, with $0\le H_j\le I$ and $H_j$ acting only on sites $j,j+1$. Let $E_0$ be the least eigenvalue of $H$ and $I$ the identity on the full chain. Put $P_j=I-H_j$ for $1\le j<n$, and use the padding convention $P_n=I$, so $n^{-1}\sum_{j=1}^n P_j=I-H/n$. For positive integers $m,\ell$, draw $\ell$ independent tuples $(J_{r,1},\ldots,J_{r,m})$, each uniformly distributed on $\{1,\ldots,n\}^m$. The sampling operator is

$$
K=\frac{(1-E_0/n)^{-m}}{\ell}\sum_{r=1}^{\ell}P_{J_{r,1}}\cdots P_{J_{r,m}},
$$

where every product is taken in the displayed order.

## Depends on

- [Qudit local Hamiltonians, frustration-freeness and spectral gap](qudit-frustration-free-hamiltonian-and-spectral-gap.md)

## Proof depends on

None.

## Sources

- Z. Landau, U. Vazirani and T. Vidick, A polynomial time algorithm for the ground state of one-dimensional gapped local Hamiltonians, Nature Physics 11 (2015), 566–569, doi:10.1038/nphys3345; arXiv:1307.5143v1, Section 2.3.1, equation (6) and Definition 2.12, p. 14.
