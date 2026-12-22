# Conditional expectation commutes with restriction by an observable indicator

Let $f$ be integrable under $μ$ with values in a real Banach space, and let $S$ be measurable for the conditioning σ-algebra $𝓖$. Conditioning the function equal to $f$ on $S$ and zero elsewhere gives, $μ$-almost everywhere, the function equal on $S$ to the conditional expectation of $f$ given $𝓖$ and zero elsewhere. Mathlib sets conditional expectation to zero if the conditioning structure is not a sub-σ-algebra or the trimmed measure is not σ-finite.

Source: Mathlib, [`MeasureTheory.condExp_indicator`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConditionalExpectation/Indicator.lean#L71 "MeasureTheory.condExp_indicator").
