# Fractions with denominators in a submonoid

Let $M$ be a commutative monoid and $S$ a submonoid. The localization $S^{-1}M$ is the quotient of $M\times S$ by the following equivalence relation. For $a,b\in M$ and $s,t\in S$, the pairs $(a,s)$ and $(b,t)$ represent the same element when there is a $c\in S$ with $c t a=c s b$, and only then.

Sources:

- [Mathlib, `Localization`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Basic.lean#L210 "Localization").
- [Mathlib, `Localization.r_iff_exists`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Basic.lean#L191 "Localization.r_iff_exists").
- [Mathlib, `Localization.mk_eq_mk_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/Basic.lean#L224 "Localization.mk_eq_mk_iff").
