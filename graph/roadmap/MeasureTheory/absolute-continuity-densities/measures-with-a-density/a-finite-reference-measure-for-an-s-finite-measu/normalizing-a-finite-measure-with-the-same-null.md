# Normalizing a finite measure with the same null sets

Let $\mu$ be an s-finite measure, meaning a countable sum of finite measures. Mathlib chooses a finite measure with the same null sets as $\mu$, taking $\mu$ itself if it is finite, and normalizes that measure on the whole space. The resulting finite reference measure is zero for $\mu=0$ (including an empty space), and a probability measure for nonzero $\mu$. For finite nonzero $\mu$ it is $\mu$ divided by its total mass; for a probability measure it is unchanged. The construction requires s-finiteness and makes no choice for measures outside that hypothesis.

Source: Mathlib, [`MeasureTheory.Measure.toFinite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/WithDensityFinite.lean#L58 "MeasureTheory.Measure.toFinite").
