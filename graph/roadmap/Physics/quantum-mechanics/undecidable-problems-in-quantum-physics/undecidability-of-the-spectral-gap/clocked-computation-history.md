# History state of a finite computation

Let $T\ge0$ be an integer. Take a clock with orthonormal basis $|0\rangle,\ldots,|T\rangle$, a finite-dimensional complex Hilbert space $V$, a unit vector $\psi_0\in V$ and unitaries $U_1,\ldots,U_T$ on $V$. Put $\psi_t=U_t\cdots U_1\psi_0$ for $1\le t\le T$. The history state in the tensor product of clock and computation spaces is

$$
\frac{1}{\sqrt{T+1}}\sum_{t=0}^T |t\rangle\otimes\psi_t.
$$

## Depends on

- [Hilbert space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Kronecker product of matrices](../../../../LinearAlgebra/matrix-algebra/kronecker-products-and-vectorization/kronecker.md)

## Sources

- T. S. Cubitt, D. Perez-Garcia and M. M. Wolf, [*Undecidability of the spectral gap*](https://arxiv.org/pdf/1502.04573v5), Forum of Mathematics, Pi 10 (2022), e14; read in arXiv:1502.04573v5, whose numbering and pages are used: Definition 31, (55), p. 70.
