# The equation RY + YR = 2X with R positive definite has a unique solution, and it is Hermitian

Let $E$ be a finite-dimensional complex inner product space, $R$ a positive definite self-adjoint operator on $E$ and $X$ a self-adjoint operator on $E$. Then there is exactly one linear $Y\colon E\to E$ with

$$
RY+YR=2X ,
$$

and this $Y$ is self-adjoint. If $(e_j)$ is an orthonormal eigenbasis of $R$ with $Re_j=r_je_j$, then $r_j>0$ and $\langle e_j,Ye_k\rangle=2\langle e_j,Xe_k\rangle/(r_j+r_k)$. Inner products are linear in the second argument.

## Depends on

- [Adjoint of a bounded operator between Hilbert spaces](../../../Analysis/operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): self-adjoint operators.

## Proof depends on

- [Spectral theorem for Hermitian matrices](../canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md): an orthonormal eigenbasis of $R$ with real eigenvalues.

## Expansion

- Formalize the statement, derived here.

## Related topics

- [Sylvester's theorem](eq-zero-of-mul-eq-mul-of-disjoint.md): the real Sylvester uniqueness theorem for disjoint spectra.

## Sources

- Derived here.
