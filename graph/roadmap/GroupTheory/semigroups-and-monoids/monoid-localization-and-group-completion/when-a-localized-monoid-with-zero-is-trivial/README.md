# When a localized monoid with zero is trivial

Let $M$ and $N$ be commutative monoids with absorbing zeros, $S$ a submonoid of $M$, and $f:M\to N$ a localization map at $S$. All elements of $N$ are equal if and only if $0\in S$.

## Idea

The distinction is whether zero is among the permitted denominators, not whether a fraction has zero numerator.

Source: [Mathlib, `Submonoid.LocalizationMap.subsingleton_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/MonoidWithZero.lean#L34 "Submonoid.LocalizationMap.subsingleton_iff").

## Statements

- [When all localized elements coincide](when-all-localized-elements-coincide.md)
- [The image of zero in a localization](the-image-of-zero-in-a-localization.md)
