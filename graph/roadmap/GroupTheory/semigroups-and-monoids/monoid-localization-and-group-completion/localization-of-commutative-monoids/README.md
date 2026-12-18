# Localization of commutative monoids

Let $M$ be a commutative monoid and $S$ a submonoid. The localization $S^{-1}M$ is the quotient of $M\times S$ by the following equivalence relation; write $a/s$ for the class of $(a,s)$. For $a,b\in M$ and $s,t\in S$, the pairs $(a,s)$ and $(b,t)$ represent the same element when there is a $c\in S$ with $c t a=c s b$, and only then. The product of $a/s$ and $b/t$ is $(ab)/(st)$, and $1/1$ is the identity.

## Idea

The extra multiplier in the equality of fractions lets the construction work without cancellation.

Sources:

- [Mathlib, `Localization`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Basic.lean#L210 "Localization").
- [Mathlib, `Localization.r_iff_exists`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Basic.lean#L191 "Localization.r_iff_exists").
- [Mathlib, `Localization.mk_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Basic.lean#L252 "Localization.mk_mul").
- [Mathlib, `Localization.mk_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Basic.lean#L257 "Localization.mk_one").
- [Mathlib, `Localization.mk_eq_mk_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Basic.lean#L224 "Localization.mk_eq_mk_iff").

## Statements

- [Fractions with denominators in a submonoid](fractions-with-denominators-in-a-submonoid.md)
- [Multiplication of monoid fractions](multiplication-of-monoid-fractions.md) — This gives the monoid operation on the quotient just defined: multiply the numerators and the denominators separately.

## In Mathlib

- [Equality of fractions via the congruence on representatives](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Basic.lean#L224 "Localization.mk_eq_mk_iff")
- [The common-multiplier description of that congruence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Basic.lean#L191 "Localization.r_iff_exists")
- [One common denominator for a finite family](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Lemmas.lean#L26 "Submonoid.IsLocalizationMap.surj_pi_of_finite")
