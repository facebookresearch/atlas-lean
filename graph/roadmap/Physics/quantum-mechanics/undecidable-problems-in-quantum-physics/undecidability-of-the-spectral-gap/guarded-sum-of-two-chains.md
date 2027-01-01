# Guarded direct sum at each site of a chain

Consider open chains on two finite-dimensional local Hilbert spaces $A$ and $B$. At each site take $A\oplus B$ with orthogonal projections $P_A,P_B$. In the guarded sum, each one-site interaction of a branch acts on its own summand and is zero on the other. Each bond interaction of that branch acts only on the two copies of its own summand and is extended by zero elsewhere. The additional guard on each consecutive pair is

$$
P_A\otimes P_B+P_B\otimes P_A.
$$

A sector is specified by choosing $A$ or $B$ at each site and taking the tensor product of the chosen spaces.

## Depends on

- [Local Hilbert](local-hilbert.md)
- [Chain Hamiltonian](chain-hamiltonian.md)
- [On Site](on-site.md)
- [On Bond](on-bond.md)
- [Kronecker product of matrices](../../../../LinearAlgebra/matrix-algebra/kronecker-products-and-vectorization/kronecker.md)

## Sources

- J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, [*Undecidability of the spectral gap in one dimension*](https://arxiv.org/pdf/1810.01858v2), Physical Review X 10 (2020), 031038; read in arXiv:1810.01858v2, whose numbering and pages are used: §III.B, p. 4, and §VII, construction in the proof of Theorem 25, p. 19.
