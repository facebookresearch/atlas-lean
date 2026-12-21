# A unit determinant tests whether a family is a basis

Let $M$ be a module over a commutative ring $R$ and let $(x_i)_{i\in I}$ be a basis indexed by a finite set $I$ with decidable equality. For any family $(y_i)_{i\in I}$ of elements of $M$, take the matrix $C$ whose column at $j$ contains the coordinates of $y_j$ in the $x$-basis. Then the $y_i$ are linearly independent and span $M$ if and only if $\det C$ is a unit of $R$. No integral-domain or nonzero-ring hypothesis is needed.

## Sources

- K. Conrad, [*Modules over a PID*](https://kconrad.math.uconn.edu/blurbs/linmultialg/modulesoverPID.pdf), PDF of 11 November 2026, Corollary 5.24, p. 21, for a finite free module over a PID. The criterion for all commutative rings, including the zero ring, is not stated there.
- Pinned Mathlib: [Module.Basis.is_basis_iff_det](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Determinant.lean#L622 "Module.Basis.is_basis_iff_det").
