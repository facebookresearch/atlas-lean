# Matrix subspace conjugacy in ZPP with an MKTP oracle

Over a finite field $\mathbb F_q$, let $V_0$ and $V_1$ each be the span of an input list of $d$ linearly independent $n\times n$ matrices. Deciding whether there is an invertible matrix $X\in\mathrm{GL}_n(\mathbb F_q)$ such that

$$
V_1=XV_0X^{-1}=\{XMX^{-1}:M\in V_0\}
$$

belongs to $\mathrm{ZPP}^{\mathrm{MKTP}}$. The same $X$ acts on the whole subspace; the algorithm uses an MKTP oracle, has zero error and has expected polynomial running time.

## Proof idea

Write each basis matrix as a row of length $n^2$ and reduce the resulting $d\times n^2$ matrix to reduced row echelon form. This gives an invariant for equality of the subspaces. In the acting group, multiplication and inversion are efficient and the matrix entries distinguish its elements. Its order is computable by counting independent rows, and a uniform random square matrix is invertible with probability bounded below by an absolute positive constant.

## Depends on

- [ZPP](../../../complexity-classes/time-and-space-complexity-classes/zpp.md)
- [KT complexity and the minimum KT problem MKTP](kt-complexity-and-mktp.md)

## Proof depends on

- [Group criteria for zero-error isomorphism with an MKTP oracle](group-criteria-for-zpp-with-mktp.md)
- [Order of the general linear group over a finite field](../../../../GroupTheory/linear-groups/card-general-linear-group-finite-field.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)
- [Uniqueness of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/is-reduced-row-echelon-unique-of-row-equ.md)

## Sources

- E. Allender, J. A. Grochow, D. van Melkebeek, C. Moore and A. Morgan, [“Minimum Circuit Size, Graph Isomorphism, and Related Problems”](https://doi.org/10.1137/17M1157970), *SIAM Journal on Computing* 47(4), 2018, §6, Corollary 6.4 (Corollary 4 in [arXiv v1](https://arxiv.org/abs/1710.09806v1)).
