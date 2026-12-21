# When a localized monoid with zero is trivial

Let $M$ and $N$ be commutative monoids with absorbing zeros, $S$ a submonoid of $M$, and $f:M\to N$ a localization map at $S$. All elements of $N$ are equal if and only if $0\in S$.

## Idea

The distinction is whether zero is among the permitted denominators, not whether a fraction has zero numerator.

Sources:

- [Mathlib, `Submonoid.LocalizationMap.subsingleton_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/MonoidWithZero.lean#L34 "Submonoid.LocalizationMap.subsingleton_iff").
- [Mathlib, `Submonoid.LocalizationMap.map_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/MonoidWithZero.lean#L41 "Submonoid.LocalizationMap.map_zero").

## Statements

- [When all localized elements coincide](when-all-localized-elements-coincide.md)
- [The image of zero in a localization](the-image-of-zero-in-a-localization.md) — This identifies the zero of $N$ with $f(0)$, so the test $0_N=1_N$ for triviality can be read as $f(0)=f(1)$.
