# Measurable inner representative

Let $(X,\mathcal S,\mu)$ be a measure space. If $A$ is measurable for the completion of $\mu$, there is a set $B\in\mathcal S$ with $B\subseteq A$ such that $B$ and $A$ agree $\mu$-almost everywhere.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §2D, 2.71(d), p. 52, with Lebesgue measure and a Borel inner set; Mathlib allows arbitrary measures.
- [Mathlib, `MeasureTheory.NullMeasurableSet.exists_measurable_subset_ae_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/NullMeasurable.lean#L214-L217).
