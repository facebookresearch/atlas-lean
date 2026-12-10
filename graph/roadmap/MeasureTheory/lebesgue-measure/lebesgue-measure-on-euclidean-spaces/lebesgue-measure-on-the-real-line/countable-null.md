# Countable sets for measures vanishing on singletons

Let $\mu$ be a measure on a measurable space $X$. Assume that each singleton has outer measure zero. For every countable subset $S\subseteq X$, one has $\mu(S)=0$, where $\mu$ is evaluated as outer measure even if $S$ is not measurable.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §2A, result 2.4, p. 15, for Lebesgue outer measure on the real line; Mathlib proves the general measure statement.
- [Mathlib, `Set.Countable.measure_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Typeclasses/NullSingletonClass.lean#L53-L56).
