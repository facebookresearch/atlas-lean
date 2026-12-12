/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Moments of the Huxley crossbridge model

The raw moments `M_k(t) = ∫ x, x^k n(x,t)` of the attachment field `n` of Huxley's crossbridge
model, and the binding moments `b_k = ∫ x, x^k f(x)` of its binding rate `f`.

Source: G. M. Donovan, "Generalized distribution-moment approximation for kinetic theories
of muscular contraction", Mathematical Biosciences 329 (2020), 108455,
https://doi.org/10.1016/j.mbs.2020.108455, p. 2, §2.2.
-/

@[expose] public section

namespace Domains.Biology.Physiology.HuxleyMoments

open MeasureTheory

/-- **Raw moments of the Huxley attachment field.** The raw moment
`M_k(t) = ∫ x, x^k n(x,t)` of the attachment field. -/
noncomputable def rawMoment (n : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, x ^ k * n x t

/-- **Binding moments of the Huxley attachment rate.** The binding moment
`b_k = ∫ x, x^k f(x)`. -/
noncomputable def bindingMoment (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x : ℝ, x ^ k * f x

end Domains.Biology.Physiology.HuxleyMoments
