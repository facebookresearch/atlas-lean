# Exponential tilting of a measure

For a measure $μ$ on a measurable space and a real function $f$, the exponential tilt weights $μ$ by the density $x↦\exp(f(x))/Z$, where $Z=\int \exp(f)\,dμ$. Mathlib converts this real density to an extended nonnegative real; it uses zero for an undefined integral and for division by zero.

## Idea

When the normalizing integral is finite and positive, tilting favors points with larger values of $f$. Adding a constant to the score multiplies both the unnormalized weights and their normalizer by the same factor.

## Statements

- [The normalized exponential density](the-normalized-exponential-density.md) — `MeasureTheory.Measure.tilted`.
