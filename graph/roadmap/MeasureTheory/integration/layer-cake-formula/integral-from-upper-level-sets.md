# The integral from upper level sets

Let $μ$ be a measure on a measurable space $X$, and let $f:X→ℝ$ be almost everywhere measurable and almost everywhere nonnegative with respect to $μ$. Then

$$\int_X \max(f(x),0)\,dμ(x) = \int_{(0,\infty)} μ(\{x\in X:f(x)\ge t\})\,dt.$$

Both integrals are nonnegative integrals with values in $[0,∞]$; the height variable on the right carries Lebesgue measure.

This is the case $p=1$ of the [layer-cake formula for powers](lintegral-rpow-eq-lintegral-meas-le-mul.md): the weight at every positive height is one.

Source: Mathlib, [`MeasureTheory.lintegral_eq_lintegral_meas_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Layercake.lean#L443 "MeasureTheory.lintegral_eq_lintegral_meas_le").
