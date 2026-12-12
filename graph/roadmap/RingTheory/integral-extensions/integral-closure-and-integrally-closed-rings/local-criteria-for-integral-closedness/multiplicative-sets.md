# Testing integral closedness with a family of denominator sets

Let $R$ be an integral domain with fraction field $K$. For each $i$ in an index set $I$, let $T_i$ be a multiplicatively closed subset of $R$ containing $1$ and consisting of nonzero elements. View $T_i^{-1}R$ inside $K$ as the subring of fractions whose denominators may be chosen in $T_i$. If each $T_i^{-1}R$ is integrally closed and

$$\bigcap_{i\in I}T_i^{-1}R=R\quad\text{inside }K,$$

then $R$ is integrally closed. The family need not be finite.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsIntegrallyClosed.of_localization_submonoid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalProperties/IntegrallyClosed.lean#L48 "IsIntegrallyClosed.of_localization_submonoid").
