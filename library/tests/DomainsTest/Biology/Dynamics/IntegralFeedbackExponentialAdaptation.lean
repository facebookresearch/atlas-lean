/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.IntegralFeedbackExponentialAdaptation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-!
# Tests for exponential perfect adaptation of the integral-feedback loop

* The state matrix with `a = 3`, `b = 2` is Hurwitz.
* For `a = 3`, `b = 2` and any input `r`, the explicit solution `e(t) = -e^{-t}`,
  `z(t) = e^{-t} + r/2` adapts: `e → 0` and `z → r/2`.
* For that solution, `|e(t)|` obeys the uniform exponential bound.
-/

namespace DomainsTest.Biology.Dynamics.IntegralFeedbackExponentialAdaptation

open Domains.Biology.Dynamics.IntegralFeedbackExponentialAdaptation
open Filter Topology

/-- The state matrix with `a = 3`, `b = 2` is Hurwitz. -/
example : (!![-3, -2; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz := by
  simpa using (exponential_perfect_adaptation (a := 3) (b := 2) (by norm_num) (by norm_num)).1

/-- For `a = 3`, `b = 2` the explicit solution `e(t) = -e^{-t}`, `z(t) = e^{-t} + r/2` has
`e → 0` and `z → r/2`. -/
example (r : ℝ) :
    Tendsto (fun t : ℝ ↦ -Real.exp (-t)) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ Real.exp (-t) + r / 2) atTop (𝓝 (r / 2)) := by
  obtain ⟨-, M, c, -, -, h⟩ :=
    exponential_perfect_adaptation (a := 3) (b := 2) (by norm_num) (by norm_num)
  have hexp (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  obtain ⟨-, -, -, he, hz⟩ := h r (fun t ↦ -Real.exp (-t)) (fun t ↦ Real.exp (-t) + r / 2)
    (fun t _ ↦ by
      convert (hexp t).neg using 1
      ring)
    (fun t _ ↦ (hexp t).add_const (r / 2))
  exact ⟨he, hz⟩

/-- For the same solution the coordinates obey the uniform exponential bound. -/
example (r : ℝ) : ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
    |-Real.exp (-t)| ≤ M * Real.exp (-(c * t)) *
      ‖![-Real.exp (-0), Real.exp (-0) + r / 2 - r / 2]‖ := by
  obtain ⟨-, M, c, hM, hc, h⟩ :=
    exponential_perfect_adaptation (a := 3) (b := 2) (by norm_num) (by norm_num)
  have hexp (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  obtain ⟨-, -, hcomp, -, -⟩ := h r (fun t ↦ -Real.exp (-t)) (fun t ↦ Real.exp (-t) + r / 2)
    (fun t _ ↦ by
      convert (hexp t).neg using 1
      ring)
    (fun t _ ↦ (hexp t).add_const (r / 2))
  exact ⟨M, c, hM, hc, fun t ht ↦ (hcomp t ht).1⟩

end DomainsTest.Biology.Dynamics.IntegralFeedbackExponentialAdaptation
