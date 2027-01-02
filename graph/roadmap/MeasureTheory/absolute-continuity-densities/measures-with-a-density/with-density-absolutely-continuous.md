# Absolute continuity of a measure with a density

Let $\mu$ be a measure on a measurable space $X$ and let $f : X \to [0,\infty]$ be any function.
Write $f\cdot\mu$ for the measure given on measurable sets $A$ by

$$
(f\cdot\mu)(A) = \int_A f\,d\mu.
$$

Here the integral is the lower integral: the supremum of $\int_A s\,d\mu$ over nonnegative
measurable simple functions $s$ with $s \leq f$ on $A$. No measurability of $f$ is required.

Then $f\cdot\mu \ll \mu$: every $\mu$-null set is also null for $f\cdot\mu$.

## Sources

- [Mathlib, `MeasureTheory.withDensity_absolutelyContinuous`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/WithDensity.lean#L159-L163) and [the definition of the weighted measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/WithDensity.lean#L38-L45).
