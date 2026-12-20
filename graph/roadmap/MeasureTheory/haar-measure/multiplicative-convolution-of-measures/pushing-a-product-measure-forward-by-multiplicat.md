# Pushing a product measure forward by multiplication

Let $M$ be a monoid with a measurable space structure and let $\mu,\nu$ be measures on $M$. Their multiplicative convolution is the pushforward of the product measure $\mu\times\nu$ by the map $(x,y)\mapsto xy$, in that order. If $\nu$ is not s-finite (not a countable sum of finite measures), the product measure is defined to be zero, so the convolution is also zero. Measurability of multiplication is not assumed in the definition. Mathlib uses its total pushforward: if multiplication is not almost everywhere measurable for the product measure, the fallback is zero for a zero product measure and a Dirac mass at a chosen point otherwise. If either input measure is zero, the convolution is zero.

Source: Mathlib, [`MeasureTheory.Measure.mconv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Group/Convolution.lean#L35 "MeasureTheory.Measure.mconv").
