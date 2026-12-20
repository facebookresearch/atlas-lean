# Replacing denominators in a finite product by coordinate projections

Let $I$ be a finite type and let $R_i$ be a commutative semiring for each $i\in I$. Let $M$ be a multiplicative submonoid of $R=\prod_{i\in I}R_i$ and let $A$ be a commutative $R$-algebra. Then $A$ is a localization of $R$ at $M$ if and only if it is a localization at the product submonoid $\prod_{i\in I}\pi_i(M)$, where $\pi_i$ is coordinate projection. The empty product is allowed.

## Sources

- Mathlib, [`IsLocalization.iff_map_piEvalRingHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Pi.lean#L51 "IsLocalization.iff_map_piEvalRingHom").
