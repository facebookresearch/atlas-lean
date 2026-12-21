# Conditional expectation and Radon–Nikodym derivatives

Let $μ$ be a finite measure absolutely continuous with respect to $ν$ on the same measurable space. Let $𝓖$ be a smaller σ-algebra on which $ν$ is σ-finite. Trim both measures to $𝓖$, meaning that only the measurable structure is reduced, not the underlying set. Their Radon–Nikodym derivative equals, almost everywhere for the trimmed $ν$, the nonnegative extended-real conversion of the conditional expectation given $𝓖$ under $ν$ of the real value of $dμ/dν$. Converting to a real sends infinity to zero; converting back sends a negative real to zero and preserves nonnegative real values.

## Idea

With fewer measurable sets one can distinguish less variation in the density. Averaging it conditionally keeps precisely the integrals visible to the smaller sigma-algebra.

## Statements

- [Conditional expectation of the original density](conditional-expectation-of-the-original-density.md) (`MeasureTheory.rnDeriv_trim`)
