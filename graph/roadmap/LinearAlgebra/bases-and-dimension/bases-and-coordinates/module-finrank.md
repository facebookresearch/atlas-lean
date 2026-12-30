# Natural number rank of a module

Let $R$ be a semiring and $M$ an additive commutative monoid with a left $R$-module structure. Write $\rho$ for the supremum of the cardinalities of the $R$-linearly independent subsets of $M$. The **natural number rank** of $M$ over $R$ is

$$
\operatorname{finrank}_R M =
\begin{cases}
 n & \text{if }\rho\text{ is the finite cardinal }n,\\
 0 & \text{if }\rho\text{ is infinite}.
\end{cases}
$$

No finite generation or freeness is assumed. If $0=1$ in $R$, the rank convention gives $1$.

## Sources

- Mathlib, [`Module.finrank`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dimension/Finrank.lean#L61-L62 "Module.finrank"), with [`Module.rank`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dimension/Basic.lean#L68-L69 "Module.rank") and the degenerate case [`Module.finrank_subsingleton`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dimension/Finrank.lean#L64-L65 "Module.finrank_subsingleton").
- Mathlib, [`Cardinal.toNat_natCast`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Cardinal/ToNat.lean#L40 "Cardinal.toNat_natCast") and [`Cardinal.toNat_apply_of_aleph0_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Cardinal/ToNat.lean#L58 "Cardinal.toNat_apply_of_aleph0_le").
