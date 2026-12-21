# Finite generation passes to monoid localizations

Let $S$ be a submonoid of a commutative monoid $M$. If both $M$ and $S$ have finite sets of monoid generators, the fractions in $S^{-1}M$ also form a finitely generated monoid.

## Idea

Build a fraction by taking a product of numerator generators and a product of denominator generators. The map $(a,s)\mapsto a/s$ is a surjective monoid homomorphism, so the images of generators of $M\times S$ generate every fraction.

Sources:

- [Mathlib, `Localization.fg`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Finite.lean#L34 "Localization.fg").
- [Mathlib, `Localization.mkHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Basic.lean#L342 "Localization.mkHom").
- [Mathlib, `Localization.mkHom_surjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Basic.lean#L348 "Localization.mkHom_surjective").

## Statements

- [Finite generators for a monoid of fractions](finite-generators-for-a-monoid-of-fractions.md)
