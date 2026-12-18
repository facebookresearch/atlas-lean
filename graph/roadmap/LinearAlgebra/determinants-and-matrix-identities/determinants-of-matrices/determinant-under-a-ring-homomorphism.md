# Determinant under a ring homomorphism

Let $\varphi:R\to S$ be a unital ring homomorphism between commutative rings with identity. Let $A$ be a square matrix over $R$ whose rows and columns are indexed by the same finite set $I$ with decidable equality. Then

$$
\varphi(\det A)=\det\bigl((\varphi(A_{ij}))_{i,j\in I}\bigr).
$$

## Sources

- Mathlib, [`RingHom.map_det`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L320-L322).
