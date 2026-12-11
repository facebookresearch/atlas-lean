# A nonzero ideal has full rank over the base PID

Let $R$ be a principal ideal domain and $S$ a commutative integral domain equipped with an $R$-algebra structure. Suppose $S$ has an $R$-basis indexed by a finite set. For any nonzero ideal $I$ of $S$,

$$\operatorname{rank}_R I=\operatorname{rank}_R S.$$

The rank on the left is the finite $R$-module rank after restricting scalars: $I$ is viewed as an $R$-submodule of $S$. The equality compares ranks over $R$, not the number of elements of $S/I$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.finrank_eq_finrank](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/FreeModule/PID.lean#L625 "Ideal.finrank_eq_finrank").
