# Conditional variance

For a real function $X$ on a space with measure $μ$ and a conditioning σ-algebra, conditional variance is the conditional mean of $(X-m)^2$, where $m$ is the conditional mean of $X$ for the same σ-algebra. Mathlib uses zero if the conditioning σ-algebra is not contained in the ambient one, the trimmed measure is not σ-finite, or the residual is not square-integrable.

## Idea

The subtraction removes the mean already predicted by the available information. Squaring measures the size of the remaining fluctuation without cancellation between signs.

## Statements

- [A conditional mean of a squared residual](a-conditional-mean-of-a-squared-residual.md) (`ProbabilityTheory.condVar`)
