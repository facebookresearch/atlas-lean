# Almost everywhere strong measurability on a measurable set of continuity

Let $X$ be a topological space with a $\sigma$-algebra containing all its open sets, $\mu$ a measure on that $\sigma$-algebra and $Y$ a pseudometrizable topological space. Suppose at least one of $X$ and $Y$ is second countable.

If $S\subseteq X$ is measurable and $f:X\to Y$ is continuous on $S$ in the relative topology, then $f$ agrees almost everywhere for the restricted measure $\mu|_S$ with a strongly measurable map $X\to Y$, that is, a pointwise limit of a sequence of measurable simple functions.

## Sources

- Mathlib, [`ContinuousOn.aestronglyMeasurable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntegrableOn.lean#L799-L811 "ContinuousOn.aestronglyMeasurable").
- Mathlib, [`MeasureTheory.AEStronglyMeasurable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/StronglyMeasurable/AEStronglyMeasurable.lean#L67-L69 "MeasureTheory.AEStronglyMeasurable") and [`MeasureTheory.StronglyMeasurable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/StronglyMeasurable/Basic.lean#L65-L66 "MeasureTheory.StronglyMeasurable") (measurability conventions).
