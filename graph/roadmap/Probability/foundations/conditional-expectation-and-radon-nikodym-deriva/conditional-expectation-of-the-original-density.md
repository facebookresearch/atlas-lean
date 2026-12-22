# Conditional expectation of the original density

Let $μ$ be a finite measure absolutely continuous with respect to $ν$ on the same measurable space. Let $𝓖$ be a smaller σ-algebra on which $ν$ is σ-finite. Trim both measures to $𝓖$, meaning that only the measurable structure is reduced, not the underlying set. Their Radon–Nikodym derivative equals, almost everywhere for the trimmed $ν$, the nonnegative extended-real conversion of the conditional expectation given $𝓖$ under $ν$ of the real value of $dμ/dν$. Converting to a real sends infinity to zero; converting back sends a negative real to zero and preserves nonnegative real values.

Source: Mathlib, [`MeasureTheory.rnDeriv_trim`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConditionalExpectation/RadonNikodym.lean#L145 "MeasureTheory.rnDeriv_trim").
