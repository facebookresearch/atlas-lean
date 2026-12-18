# Ground space of unitary propagation on a clock path

For $T\ge1$ unitary steps $U_t$ on a nonzero finite-dimensional complex Hilbert space $V$, take clock basis states $|t\rangle$ indexed by $0\le t\le T$. Write $E_{ab}=|a\rangle\langle b|$ and $I=I_V$. The operator

$$
\sum_{t=1}^T\left((E_{tt}+E_{t-1,t-1})\otimes I-E_{t,t-1}\otimes U_t-E_{t-1,t}\otimes U_t^\dagger\right)
$$

has ground energy zero. Its ground space is spanned by the history states of these steps as the initial unit vector varies over $V$. Here $\dagger$ denotes the adjoint.

## Depends on

- [History state of a finite computation](clocked-computation-history.md)
- [Kronecker product of matrices](../../../../LinearAlgebra/matrix-algebra/kronecker-products-and-vectorization/kronecker.md)
- [Ground Energy](ground-energy.md)

## Proof depends on

- [Propagation Hamiltonian spectral gap](../../../../TheoryOfComputation/randomized-and-quantum-complexity/propagation-hamiltonian-spectral-gap.md)
- [Weighted Laplacian of a multigraph](../../../../GraphTheory/algebraic-graph-theory/part-01/graph-laplacians-and-cheeger-s-inequality/laplacian.md)
- [The Laplacian of nonnegative weights is positive semidefinite](../../../../GraphTheory/algebraic-graph-theory/part-01/graph-laplacians-and-cheeger-s-inequality/pos-semidef-laplacian.md)

## Sources

- T. S. Cubitt, D. Perez-Garcia and M. M. Wolf, [*Undecidability of the spectral gap*](https://arxiv.org/pdf/1502.04573v5), Forum of Mathematics, Pi 10 (2022), e14; read in arXiv:1502.04573v5, whose numbering and pages are used: §4, pp. 70–71, discussion following Definition 31 and (57)–(58).
