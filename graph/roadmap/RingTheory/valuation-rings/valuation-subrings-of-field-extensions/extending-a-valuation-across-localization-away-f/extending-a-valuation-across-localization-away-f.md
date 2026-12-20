# Extending a valuation across localization away from its support

Let $R$ be a commutative ring and $v$ a multiplicative valuation on $R$ with values in a linearly ordered commutative group with zero. Let $S$ be a multiplicative submonoid of $R$ with $v(s)\ne0$ for every $s\in S$, and let $B$ localize $R$ at $S$. The extension of $v$ to $B$ assigns to a fraction $a/s$ the value $v(a)v(s)^{-1}$. Here inversion uses the group-with-zero convention that zero has inverse zero, but no denominator in this formula has value zero.

## Sources

- Mathlib, [`Valuation.extendToLocalization`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/ExtendToLocalization.lean#L28 "Valuation.extendToLocalization").
- Mathlib, [`Valuation.extendToLocalization_mk'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/ExtendToLocalization.lean#L52 "Valuation.extendToLocalization_mk'") (value on a fraction).
