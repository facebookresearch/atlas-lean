# Restricting conditional expectation to an observable event

Let $f$ be integrable under $μ$ with values in a real Banach space, and let $S$ be measurable for the conditioning σ-algebra $𝓖$. Conditioning the function equal to $f$ on $S$ and zero elsewhere gives, $μ$-almost everywhere, the function equal on $S$ to the conditional expectation of $f$ given $𝓖$ and zero elsewhere. Mathlib sets conditional expectation to zero if the conditioning structure is not a sub-σ-algebra or the trimmed measure is not σ-finite.

## Idea

Knowing $𝓖$ already determines whether $S$ occurred. Multiplying by its indicator therefore discards the same outcomes before and after conditioning.

## Statements

- [Conditional expectation commutes with restriction by an observable indicator](conditional-expectation-commutes-with-restrictio.md) (`MeasureTheory.condExp_indicator`)
