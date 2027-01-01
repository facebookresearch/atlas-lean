# Special orthogonal group of matrices

Let $S$ be a finite index set with decidable equality and let $R$ be a commutative ring with identity. The **special orthogonal group** here is the multiplicative submonoid of $S\times S$ matrices $A$ over $R$ satisfying

$$
A A^{\mathsf T}=I_S,\qquad \det A=1,
$$

where $I_S$ is the identity matrix. Equivalently one may use $A^{\mathsf T} A=I_S$ in the first condition. This is the matrix convention even when $2$ is not invertible in $R$. For $S=\varnothing$ the only matrix is the empty identity.

## Sources

- Mathlib, [`Matrix.specialOrthogonalGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/UnitaryGroup.lean#L335-L337 "Matrix.specialOrthogonalGroup"), [`Matrix.mem_specialOrthogonalGroup_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/UnitaryGroup.lean#L345-L347 "Matrix.mem_specialOrthogonalGroup_iff") and the [two orthogonality conditions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/UnitaryGroup.lean#L319-L325).
