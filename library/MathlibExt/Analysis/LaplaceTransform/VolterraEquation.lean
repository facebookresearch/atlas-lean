/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Volterra integral equations with a convolution kernel

Given a forcing `f` and a kernel `g`, a solution of the Volterra integral equation with forcing `f`
and convolution kernel `g` is a function `x` with `x t = f t + ∫ u in 0..t, g (t - u) * x u` at
every time `t ≥ 0`, the integral existing.

## Main definitions

* `MathlibExt.Analysis.LaplaceTransform.SolvesVolterraConvolutionEquation`: `x` solves the
  Volterra integral equation with forcing `f` and convolution kernel `g`.

## Implementation notes

The functions `f`, `g` and `x` are real functions on `ℝ`; only their values on `[0, ∞)` enter. The
integral exists when its integrand is interval integrable on `[0, t]`, and it is then the interval
integral `∫ u in 0..t`.

The discrete-time analogue on `ℕ`, with the sum `∑ k ∈ Finset.range (n + 1), f k * Z (n - k)` in
place of the integral, is `MathlibExt.Probability.Renewal.IsRenewalSolution`. Neither notion is a
special case of the other, so the two definitions do not duplicate each other.

## References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§6.3.1, equation (6.2),
  p. 308; §6.3.3, p. 311) (not read; unverified)][leblDiffyQsV611]
-/

@[expose] public section

open MeasureTheory

namespace MathlibExt.Analysis.LaplaceTransform

/-- **Volterra integral equation with a convolution kernel.** Let $f, g : [0, \infty) \to \mathbb R$
be given. A solution of the Volterra integral equation with forcing $f$ and convolution kernel $g$
is a function $x : [0, \infty) \to \mathbb R$ for which, at every $t \ge 0$, the integral
$\int_0^t g(t - u) x(u) \, du$ exists and

$$x(t) = f(t) + \int_0^t g(t - u) x(u) \, du.$$

Here the integral exists when its integrand is integrable on $[0, t]$.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§6.3.1,
equation (6.2), p. 308; §6.3.3, p. 311) (not read; unverified)][leblDiffyQsV611]. -/
def SolvesVolterraConvolutionEquation (f g x : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, IntervalIntegrable (fun u => g (t - u) * x u) volume 0 t ∧
    x t = f t + ∫ u in (0)..t, g (t - u) * x u

end MathlibExt.Analysis.LaplaceTransform
