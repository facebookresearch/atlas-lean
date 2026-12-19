# Integrability on a finite-measure set from an almost everywhere bound

Let $\mu$ be a measure on a measurable space $X$ and let $S\subseteq X$ have $\mu(S)<\infty$, with no measurability assumption on $S$. Let $E$ be a normed additive commutative group and $f:X\to E$. Suppose that for the restricted measure $\mu|_S$ the function $f$ agrees almost everywhere with a strongly measurable function, and that for some real $C$ one has $\|f(x)\|\le C$ almost everywhere for that same measure.

Here $\mu(S)=\mu^*(S)$ uses the associated outer measure, and for each measurable $A\subseteq X$ the restriction satisfies $(\mu|_S)(A)=\mu^*(A\cap S)$.

Then $f$ is integrable on $S$ for $\mu$: it is almost everywhere strongly measurable for $\mu|_S$ and the extended nonnegative integral $\int_X \|f(x)\|\,d(\mu|_S)(x)$ is finite. This is not the totalized Bochner integral.

## Sources

- Mathlib, [`MeasureTheory.Measure.restrict_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Restrict.lean#L75-L76) for the restriction on measurable test sets.
- Mathlib, [`MeasureTheory.IntegrableOn.of_bound`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntegrableOn.lean#L176-L178 "MeasureTheory.IntegrableOn.of_bound").
- Mathlib, [`MeasureTheory.AEStronglyMeasurable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/StronglyMeasurable/AEStronglyMeasurable.lean#L67-L69 "MeasureTheory.AEStronglyMeasurable") and [`MeasureTheory.StronglyMeasurable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/StronglyMeasurable/Basic.lean#L65-L66 "MeasureTheory.StronglyMeasurable") (measurability conventions).
- Mathlib, [`MeasureTheory.IntegrableOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntegrableOn.lean#L94-L95 "MeasureTheory.IntegrableOn"), [`MeasureTheory.Integrable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/L1Space/Integrable.lean#L57-L59 "MeasureTheory.Integrable") and [`MeasureTheory.HasFiniteIntegral`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/L1Space/HasFiniteIntegral.lean#L92-L94 "MeasureTheory.HasFiniteIntegral") (integrability conventions).
