# Localization at powers of one element

For a commutative monoid $M$ and an element $x\in M$, localizing away from $x$ means using precisely the powers $x^n$, with $n$ a nonnegative integer, as denominators. These fractions multiply by multiplying numerators and denominators; $1/1$ is the identity.

## Idea

To map these fractions into a commutative monoid, it is enough to know where the elements of $M$ go and that the image of $x$ is invertible: its inverse supplies the image of $1/x$.

Sources:

- [Mathlib, `Localization.Away`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Away.lean#L140 "Localization.Away").
- [Mathlib, `Localization.mk_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Basic.lean#L252 "Localization.mk_mul").
- [Mathlib, `Localization.mk_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Basic.lean#L257 "Localization.mk_one").
- [Mathlib, `Submonoid.LocalizationMap.AwayMap.lift`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Away.lean#L55 "Submonoid.LocalizationMap.AwayMap.lift").
- [Mathlib, `Submonoid.LocalizationMap.AwayMap.lift_comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Away.lean#L67 "Submonoid.LocalizationMap.AwayMap.lift_comp").
- [Mathlib, `Localization.Away.invSelf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Away.lean#L148 "Localization.Away.invSelf").

## Statements

- [Fractions with power denominators](fractions-with-power-denominators.md)
- [The reciprocal of the chosen element](the-reciprocal-of-the-chosen-element.md) — This exhibits what inverting the chosen element means in the localization: its reciprocal is the fraction $1/x$.
