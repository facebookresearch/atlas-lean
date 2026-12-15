/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integral means of the derivative on circles

For a function `f : ℂ → ℂ`, a real exponent `t` and a radius `r`, the integral mean
`I_f(t, r) = (2π)⁻¹ ∫_{-π}^{π} |f'(r e^{iθ})|^t dθ` of `|f'|^t` over the circle of radius `r`.
Here `f'` is the complex derivative, set to zero wherever it does not exist, and the integral is
taken to be zero if not interval integrable. These means enter the integral means spectrum of
univalent functions and Brennan's conjecture.
-/

@[expose] public section

namespace MathlibExt.Analysis.Complex.DerivativeIntegralMeans

/-- **Integral means of the derivative.** For a function $f : \mathbb{C} \to \mathbb{C}$, a real
exponent $t$ and a real radius $r$,
$$I_f(t, r) = \frac{1}{2\pi} \int_{-\pi}^{\pi} |f'(r e^{i\theta})|^t \, d\theta,$$
where $f'$ is the complex derivative, set to zero wherever it does not exist, and the real power
$x^t$ of $x \ge 0$ is Mathlib's `Real.rpow`. The integral is taken to be zero if not interval
integrable.

Source: [D. Bertilsson, On Brennan's conjecture in conformal mapping][bertilsson1999brennan],
Section 1.1, (1.5), p. 2, which integrates $|f'(z)|^t$ over the circle $|z| = r$ in the angular
measure, without the factor $1/(2\pi)$. -/
noncomputable def integralMean (f : ℂ → ℂ) (t r : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ θ in (-Real.pi)..Real.pi, ‖deriv f (r * Complex.exp (θ * Complex.I))‖ ^ t

end MathlibExt.Analysis.Complex.DerivativeIntegralMeans
