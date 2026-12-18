# One-site extension preserves viability error

Let $n,d\ge 2$ be integers, and let $H=\sum_{j=1}^{n-1}H_j$ act on $(\mathbb C^d)^{\otimes n}$, with each Hermitian term $H_j$ supported on sites $j,j+1$ and $0\le H_j\le I$. Assume $H$ has a unique unit ground state up to phase, represented by $\Omega$, and spectral gap $\gamma>0$ from its lowest eigenvalue to its next eigenvalue. Set $\delta=(\gamma/169)^2/n$. For integers $2\le i\le n$ and $s,b\ge 1$, let $S$ be $(i-1,s,b,\delta)$-viable for $\Omega$. If $e_1,\ldots,e_d$ is the standard basis of the new site $\mathbb C^d$, then

$$
S^+=\{v\otimes e_a:\ v\in S,\ 1\le a\le d\}
$$

is $(i,ds,b,\delta)$-viable for $\Omega$.

## Depends on

- [Viable prefix set for a quantum state](lvv-viable-prefix-set.md)
- [Qudit local Hamiltonians, frustration-freeness and spectral gap](qudit-frustration-free-hamiltonian-and-spectral-gap.md)

## Proof depends on

None.

## Sources

- Z. Landau, U. Vazirani and T. Vidick, A polynomial time algorithm for the ground state of one-dimensional gapped local Hamiltonians, Nature Physics 11 (2015), 566–569, doi:10.1038/nphys3345; arXiv:1307.5143v1, Section 2.1, Claim 2.1, p. 7, and Section 1, p. 5 (definition of the error parameter).
