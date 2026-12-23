# Special linear group over a commutative ring

Let $R$ be a commutative ring with identity and $J$ a finite index set with decidable equality. The special linear group $\mathrm{SL}_J(R)$ consists of the matrices $M$ with rows and columns indexed by $J$, entries in $R$ and $\det M=1$. The operation is matrix multiplication. For an empty index set the empty matrix has determinant $1$. For a nonnegative integer $n$ and $J=\{j\in\mathbb Z:0\le j<n\}$ write $\mathrm{SL}(n,R)$.

## Sources

- Mathlib, [`Matrix.SpecialLinearGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean#L70 "Matrix.SpecialLinearGroup"), with [`Matrix.SpecialLinearGroup.coe_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean#L165 "Matrix.SpecialLinearGroup.coe_mul") for multiplication and [`Matrix.det_isEmpty`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L96 "Matrix.det_isEmpty") for the empty determinant.
