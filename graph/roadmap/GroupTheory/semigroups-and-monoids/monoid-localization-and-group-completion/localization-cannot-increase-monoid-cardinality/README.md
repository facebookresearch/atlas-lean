# Localization cannot increase monoid cardinality

For a commutative monoid $M$ and any submonoid $S$, the cardinality of the localization $S^{-1}M$ is at most the cardinality of $M$. No finiteness is assumed.

## Idea

For infinite $M$, even the pairs in $M\times S$ are no more numerous than the elements of $M$, before any pairs are identified. For finite $M$, every fraction already has a representative with denominator $1$.

Sources:

- [Mathlib, `Localization.cardinalMk_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Cardinality.lean#L28 "Localization.cardinalMk_le").
- [Mathlib, `OreLocalization.cardinalMk_le_max`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OreLocalization/Cardinality.lean#L68 "OreLocalization.cardinalMk_le_max").
- [Mathlib, `OreLocalization.oreDiv_one_surjective_of_finite_right`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OreLocalization/Cardinality.lean#L50 "OreLocalization.oreDiv_one_surjective_of_finite_right").

## Statements

- [Localization does not increase cardinality](localization-does-not-increase-cardinality.md)
