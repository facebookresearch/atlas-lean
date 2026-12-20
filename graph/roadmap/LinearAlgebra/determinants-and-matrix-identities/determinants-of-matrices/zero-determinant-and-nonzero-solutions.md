# Zero determinant and nonzero solutions of a homogeneous system

Let $R$ be an [integral domain](../../../Algebra/rings-and-fields/domain.md) and $I$ a finite set with decidable equality. For a square matrix $A=(a_{ij})_{i,j\in I}$ over $R$, the homogeneous system

$$
\sum_{j\in I} a_{ij}v_j=0\qquad(i\in I)
$$

has a solution $v\in R^I$ with $v\ne 0$ if and only if $\det A=0$. This includes $I=\varnothing$: the only vector is zero and the empty determinant is $1$.

## Sources

- Pinned Mathlib: [Matrix.exists_mulVec_eq_zero_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/ToLinearEquiv.lean#L159 "Matrix.exists_mulVec_eq_zero_iff") and [Matrix.det_isEmpty](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L96 "Matrix.det_isEmpty").
- J. S. Milne, [*Algebraic Geometry*](https://www.jmilne.org/math/CourseNotes/AG.pdf), v6.10 (11 November 2024), Chapter 7, §d, proof of Proposition 7.27, p. 166, uses the field case for the coefficient system of (33).
