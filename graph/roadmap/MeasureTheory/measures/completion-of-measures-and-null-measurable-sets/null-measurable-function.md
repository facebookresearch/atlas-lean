# Measurability of a map from a completed space

Let $(X,\mathcal S,\mu)$ be a measure space. Given a measurable space $(Y,\mathcal T)$, a function $f:X\to Y$ is null-measurable for $\mu$ if $f^{-1}(B)$ is measurable for the completion of $\mu$ for every $B\in\mathcal T$.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §2E, Definition 2.94, p. 69, for real Lebesgue measurability; the arbitrary measure and codomain are from Mathlib.
- [Mathlib, `MeasureTheory.NullMeasurable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/NullMeasurable.lean#L391-L395).
