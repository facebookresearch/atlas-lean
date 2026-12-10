# Measurability up to a null set

Let $(X,\mathcal S,\mu)$ be a measure space. A subset $A\subseteq X$ is null-measurable for $\mu$ if some $B\in\mathcal S$ satisfies $\mu^*(A\mathbin{\triangle}B)=0$. Here $\mu^*$ is outer measure and $A\mathbin{\triangle}B$ consists of the points belonging to exactly one of the two sets.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §2D, Definition 2.70 and 2.71(d,g), p. 52, for Borel sets and Lebesgue outer measure on the line; Mathlib states the general notion.
- [Mathlib, `MeasureTheory.NullMeasurableSet`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/NullMeasurable.lean#L86-L93).
