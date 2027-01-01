# Real-line integral under scalar dilation

Let $F$ be a real normed space. For any function $g:\mathbb R\to F$ and any real scalar $a$,

$$
\int_{\mathbb R}g(ax)\,dx=|a^{-1}|\int_{\mathbb R}g(y)\,dy.
$$

Both integrals are Bochner integrals for Lebesgue measure. An integral is zero for a nonintegrable integrand or an incomplete target, and $0^{-1}=0$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`MeasureTheory.Measure.integral_comp_mul_left`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Haar/NormedSpace.lean#L151-L153 "MeasureTheory.Measure.integral_comp_mul_left").
- Same revision, [Bochner integral conventions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L203-L216).
