# Measurable representative for a countably generated target

Let $(X,\mathcal S,\mu)$ be a measure space. Let $(Y,\mathcal T)$ have a countably generated σ-algebra. Suppose $f:X\to Y$ has completion-measurable preimage for each $B\in\mathcal T$. Then there is a map $g:X\to Y$ measurable for the original σ-algebra $\mathcal S$ such that $f=g$ outside a set of $\mu$-outer measure zero.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §2E, 2.95, p. 70, for a Lebesgue measurable function on the real line and a Borel representative; the countably generated target form is in Mathlib.
- [Mathlib, `MeasureTheory.NullMeasurable.aemeasurable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/AEMeasurable.lean#L374-L377).
