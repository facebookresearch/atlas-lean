# Conditional expectation of extended nonnegative functions

For $X$ valued in $[0,∞]$, a measure $P$ and a proposed conditioning σ-algebra $𝓖$, Mathlib defines the conditional Lebesgue expectation to be zero if $𝓖$ is not a sub-σ-algebra or $P$ trimmed to $𝓖$ is not σ-finite. Otherwise it returns $X$ itself if $X$ is $𝓖$-measurable; in the remaining case it takes the Radon–Nikodym density of the measure weighted by $X$ and trimmed to $𝓖$, relative to the trimmed $P$. This density is the one in a chosen Lebesgue decomposition into singular and absolutely continuous parts; if no such decomposition exists, Mathlib uses the zero function.

## Idea

Trimming keeps the underlying outcomes but retains only observable events. Comparing weighted mass with ordinary mass on those events produces a conditional density, without first converting infinite values to real numbers.

## Statements

- [The extended nonnegative conditional expectation](the-extended-nonnegative-conditional-expectation.md) (`MeasureTheory.condLExp`)
