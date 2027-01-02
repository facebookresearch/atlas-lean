# Linear independence on finite subfamilies

Let $R$ be a semiring, $M$ a left $R$-semimodule and $(v_i)_{i\in I}$ a family in $M$. The family is linearly independent over $R$ if and only if for every finite subset $S\subseteq I$ the restricted family $(v_i)_{i\in S}$ is linearly independent over $R$.

Linear independence means uniqueness of finitely supported coefficients for each linear combination. The subsets are taken in the index set, so distinct indices are kept distinct even if their vectors coincide. The empty family is allowed and is linearly independent.

## Sources

- Mathlib, [`linearIndependent_iff_finset_linearIndependent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/LinearIndependent/Defs.lean#L293-L297) in `Mathlib.LinearAlgebra.LinearIndependent.Defs`.
