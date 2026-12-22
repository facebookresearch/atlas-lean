# The normalized exponential density

For a measure $μ$ on a measurable space and a real function $f$, the exponential tilt weights $μ$ by the density $x↦\exp(f(x))/Z$, where $Z=\int \exp(f)\,dμ$. Mathlib converts this real density to an extended nonnegative real; it uses zero for an undefined integral and for division by zero.

Source: Mathlib, [`MeasureTheory.Measure.tilted`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Tilted.lean#L41 "MeasureTheory.Measure.tilted").
