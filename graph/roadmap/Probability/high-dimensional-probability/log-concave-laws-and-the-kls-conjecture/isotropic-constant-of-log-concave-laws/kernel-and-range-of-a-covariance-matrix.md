# Kernel and range of a covariance matrix

Let $\nu$ be a probability measure on $\mathbb R^n$ with $\int|y|^2\,d\nu(y)<\infty$, mean $m$ and covariance matrix $C$. Then $v^{\mathsf T}Cv=\int(v\cdot(y-m))^2\,d\nu(y)$ for every $v\in\mathbb R^n$, so $C$ is symmetric and positive semidefinite. Moreover $Cv=0$ exactly when $v\cdot(y-m)=0$ for $\nu$-almost every $y$, and the range of $C$ is the orthogonal complement of its kernel.

## Depends on

- [Covariance matrix](covariance-matrix.md)
- [Orthogonal complement in a Hilbert space](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md)
- [Range of a linear map as a subspace of its target](../../../../Algebra/modules/range-linear-map.md)

## Proof depends on

- [A positive semidefinite form vanishes exactly on the kernel](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/dot-product-mul-vec-zero-iff.md): $v^{\mathsf T}Cv=0$ exactly when $Cv=0$.
- A nonnegative integrable function with integral zero vanishes almost everywhere (Mathlib, `MeasureTheory.integral_eq_zero_iff_of_nonneg`).
- The orthogonal complement of the range of a continuous linear map is the kernel of its adjoint (Mathlib, `ContinuousLinearMap.orthogonal_range`).
- A subspace of a finite-dimensional inner product space equals the orthogonal complement of its orthogonal complement (Mathlib, `Submodule.orthogonal_orthogonal`).

## Expansion

- Formalize the kernel and range of a covariance matrix.

## Sources

- The result is derived here.
